module

public import GWIPG.Iteration
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

def AccumulationPoint (x : ℕ → Plan ι κ) (p : Plan ι κ) : Prop :=
  ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ Tendsto (x ∘ subseq) atTop (𝓝 p)

def Stationary (a : ι → ℝ) (b : κ → ℝ) (obj : Objective ι κ) (p : Plan ι κ) : Prop :=
  p ∈ transport a b ∧ ∀ q ∈ transport a b, 0 ≤ ⟪obj.grad p, q - p⟫_ℝ

/-- 论文 v2 定理 2.1 的四项结论。 -/
structure Theorem21 (run : Run a b obj γ) (shadow : ℕ → Plan ι κ) (valueLimit : ℝ) : Prop where
  shadow_mem : ∀ k, shadow k ∈ transport a b
  shadow_close : ∀ k, ‖shadow k - run.iterates k‖ ≤
    2 * Real.sqrt (Fintype.card ι + Fintype.card κ) *
      ‖marginalMap (run.iterates k) - packMarginals a b‖
  iterates_bounded : Bornology.IsBounded (Set.range run.iterates)
  shadow_bounded : Bornology.IsBounded (Set.range shadow)
  sufficient_descent : ∀ k, obj.value (shadow (k + 1)) - obj.value (shadow k) ≤
    -(γ - obj.L) / 2 * ‖shadow (k + 1) - run.iterates k‖ ^ 2 -
      γ / 2 * ‖shadow k - run.iterates (k + 1)‖ ^ 2 + run.descentError k
  objective_tendsto : Tendsto (fun k => obj.value (shadow k)) atTop (𝓝 valueLimit)
  forward_gap_tendsto : Tendsto (fun k => ‖shadow (k + 1) - run.iterates k‖) atTop (𝓝 0)
  backward_gap_tendsto : Tendsto (fun k => ‖shadow k - run.iterates (k + 1)‖) atTop (𝓝 0)
  same_accumulation_points : ∀ p, AccumulationPoint run.iterates p ↔ AccumulationPoint shadow p
  exists_accumulation_point : ∃ p, AccumulationPoint run.iterates p
  accumulation_stationary : ∀ p, AccumulationPoint run.iterates p →
    Stationary a b obj p ∧ obj.value p = valueLimit

theorem summable_sq {e : ℕ → ℝ} (he : Summable e) (hn : ∀ k, 0 ≤ e k) :
    Summable (fun k => e k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg (e k)) (fun k => ?_) (he.mul_left (∑' j, e j))
  have hb : e k ≤ ∑' j, e j := he.le_tsum k fun j _ => hn j
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hb (hn k)

private theorem tendsto_of_almost_decreasing {v e : ℕ → ℝ} {lower : ℝ}
    (hlower : ∀ k, lower ≤ v k) (he : Summable e)
    (hstep : ∀ k, v (k + 1) ≤ v k + e k) :
    ∃ l, Tendsto v atTop (𝓝 l) := by
  let partialSum (k : ℕ) := ∑ i ∈ Finset.range k, e i
  let corrected (k : ℕ) := v k - partialSum k
  have hpartial : Tendsto partialSum atTop (𝓝 (∑' k, e k)) := he.hasSum.tendsto_sum_nat
  have hanti : Antitone corrected := antitone_nat_of_succ_le fun k => by
    dsimp [corrected, partialSum]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  obtain ⟨upper, hupper⟩ := (Metric.isBounded_range_of_tendsto partialSum hpartial).bddAbove
  have hb : BddBelow (Set.range corrected) := by
    refine ⟨lower - upper, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hu : partialSum k ≤ upper := hupper (Set.mem_range_self k)
    dsimp [corrected]
    linarith [hlower k]
  have hlimit := (tendsto_atTop_ciInf hanti hb).add hpartial
  exact ⟨_, by simpa only [corrected, sub_add_cancel] using hlimit⟩

theorem tendsto_of_scaled_square_bound {gap upper : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hgap : ∀ k, 0 ≤ gap k) (hupper : Tendsto upper atTop (𝓝 0))
    (hle : ∀ k, c * gap k ^ 2 ≤ upper k) : Tendsto gap atTop (𝓝 0) := by
  have hsq : Tendsto (fun k => gap k ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => upper k / c) (fun k => sq_nonneg (gap k)) (fun k => ?_) ?_
    · exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hle k)
    · simpa only [zero_div] using hupper.div_const c
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (hgap _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

theorem tendsto_of_norm_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {u v : ℕ → E} {p : E} (hu : Tendsto u atTop (𝓝 p))
    (hgap : Tendsto (fun k => ‖v k - u k‖) atTop (𝓝 0)) : Tendsto v atTop (𝓝 p) := by
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hgap
  simpa only [sub_add_cancel, zero_add] using hsub.add hu

private theorem isBounded_range_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {B : ℝ} (hB : ∀ k, ‖x k‖ ≤ B) : Bornology.IsBounded (Set.range x) :=
  (Metric.isBounded_iff_subset_closedBall 0).2 ⟨B, by
    rintro _ ⟨k, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB k⟩

/-- 由 Algorithm 1 的 (2.1)、(2.3) 与误差可求和，推出论文 v2 定理 2.1。 -/
theorem theorem_2_1 (run : Run a b obj γ) (hγ : obj.L < γ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haMass : ∑ i, a i = 1) (hbMass : ∑ j, b j = 1)
    (hε : Summable run.tolerance) :
    ∃ shadow valueLimit, Theorem21 run shadow valueLimit := by
  have hγpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  have hstepPos : 0 < (γ - obj.L) / 2 := by linarith
  let d : ℝ := Fintype.card ι + Fintype.card κ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let repair := 2 * Real.sqrt d
  have hrepair : 0 ≤ repair := by dsimp [repair]; positivity
  have hsum := run.summable_initializedTolerance hε
  have hE : 0 ≤ run.totalTolerance := tsum_nonneg run.initializedTolerance_nonneg
  have hEbound (k : ℕ) : run.initializedTolerance k ≤ run.totalTolerance :=
    hsum.le_tsum k fun j _ => run.initializedTolerance_nonneg j
  have hrepairAt (k : ℕ) : ∃ p ∈ transport a b,
      ‖p - run.iterates k‖ ≤ repair * ‖marginalMap (run.iterates k) - packMarginals a b‖ := by
    obtain ⟨p, hp, hdist⟩ :=
      repair_marginals ha hb (haMass.trans hbMass.symm) (run.iterates_nonnegative k)
    rw [norm_sub_rev] at hdist
    exact ⟨p, hp, hdist⟩
  choose shadow hmem hclose using hrepairAt
  have hcloseErr (k : ℕ) : ‖shadow k - run.iterates k‖ ≤ repair * run.initializedTolerance k :=
    (hclose k).trans (mul_le_mul_of_nonneg_left (run.residual_le_initializedTolerance k) hrepair)
  have hshadow (k : ℕ) : ‖shadow k‖ ≤ 1 := norm_le_one_of_mem_transport haMass (hmem k)
  have hiter (k : ℕ) : ‖run.iterates k‖ ≤ 1 + repair * run.totalTolerance := calc
    _ ≤ ‖run.iterates k - shadow k‖ + ‖shadow k‖ := by
      rw [add_comm]
      exact norm_le_norm_add_norm_sub' _ _
    _ ≤ repair * run.totalTolerance + 1 := by
      rw [norm_sub_rev]
      exact add_le_add ((hcloseErr k).trans (mul_le_mul_of_nonneg_left (hEbound k) hrepair)) (hshadow k)
    _ = _ := add_comm _ _
  let normalError := (6 * run.totalTolerance + 4) * 2 * γ * d
  have hnormal (k : ℕ) (q : Plan ι κ) (hq : q ∈ transport a b) :
      ⟪-(obj.grad (run.iterates k) + γ • (run.iterates (k + 1) - run.iterates k)),
        q - shadow (k + 1)⟫_ℝ ≤ normalError * run.tolerance k := by
    have h := hclose (k + 1)
    rw [norm_sub_rev] at h
    exact run.approximate_normal hγ haMass hE k (hmem (k + 1)) hq h (hiter k) (hiter (k + 1))
  have hdesc (k : ℕ) := run.shadow_descent hγ k (hcloseErr k) (hcloseErr (k + 1))
    (hnormal k (shadow k) (hmem k))
  have herror : Summable run.descentError := by
    have hsq0 := summable_sq hsum run.initializedTolerance_nonneg
    have hsq1 := summable_sq hε run.tolerance_nonnegative
    exact ((hsq0.add hsq1).mul_left (4 * γ * d)).add (hε.mul_left normalError)
  obtain ⟨lower, hlower⟩ := (transport_compact b haMass).bddBelow_image obj.continuous_value.continuousOn
  obtain ⟨valueLimit, hlimit⟩ := tendsto_of_almost_decreasing
      (v := fun k => obj.value (shadow k))
      (fun k => hlower ⟨shadow k, hmem k, rfl⟩) herror (fun k => by
        have hgap1 := mul_nonneg hstepPos.le (sq_nonneg ‖shadow (k + 1) - run.iterates k‖)
        have hgap2 := mul_nonneg (by positivity : 0 ≤ γ / 2) (sq_nonneg ‖shadow k - run.iterates (k + 1)‖)
        linarith [hdesc k])
  have hsuc : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hupper : Tendsto
      (fun k => obj.value (shadow k) - obj.value (shadow (k + 1)) + run.descentError k)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, zero_add] using
      (hlimit.sub (hlimit.comp hsuc)).add herror.tendsto_atTop_zero
  have hforward : Tendsto (fun k => ‖shadow (k + 1) - run.iterates k‖) atTop (𝓝 0) := by
    refine tendsto_of_scaled_square_bound hstepPos (fun _ => norm_nonneg _) hupper fun k => ?_
    have hterm := mul_nonneg (by positivity : 0 ≤ γ / 2) (sq_nonneg ‖shadow k - run.iterates (k + 1)‖)
    linarith [hdesc k]
  have hbackward : Tendsto (fun k => ‖shadow k - run.iterates (k + 1)‖) atTop (𝓝 0) := by
    refine tendsto_of_scaled_square_bound (by positivity : 0 < γ / 2) (fun _ => norm_nonneg _) hupper
      fun k => ?_
    have hterm := mul_nonneg hstepPos.le (sq_nonneg ‖shadow (k + 1) - run.iterates k‖)
    linarith [hdesc k]
  have hgap : Tendsto (fun k => ‖shadow k - run.iterates k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hcloseErr ?_
    simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul repair
  have hgapRev : Tendsto (fun k => ‖run.iterates k - shadow k‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using hgap
  have hbounded := isBounded_range_of_norm_le hiter
  have hsame (p : Plan ι κ) : AccumulationPoint run.iterates p ↔ AccumulationPoint shadow p := by
    constructor
    · rintro ⟨subseq, hmono, hconv⟩
      exact ⟨subseq, hmono, tendsto_of_norm_sub_tendsto_zero hconv (hgap.comp hmono.tendsto_atTop)⟩
    · rintro ⟨subseq, hmono, hconv⟩
      exact ⟨subseq, hmono, tendsto_of_norm_sub_tendsto_zero hconv (hgapRev.comp hmono.tendsto_atTop)⟩
  have hexists : ∃ p, AccumulationPoint run.iterates p := by
    obtain ⟨p, _, hsubseq⟩ :=
      tendsto_subseq_of_bounded hbounded (fun k => Set.mem_range_self (f := run.iterates) k)
    exact ⟨p, hsubseq⟩
  refine ⟨shadow, valueLimit, ⟨hmem, hclose, hbounded, isBounded_range_of_norm_le hshadow, hdesc,
    hlimit, hforward, hbackward, hsame, hexists, ?_⟩⟩
  intro p hp
  obtain ⟨subseq, hmono, hconv⟩ := hp
  have hsch := tendsto_of_norm_sub_tendsto_zero hconv (hgap.comp hmono.tendsto_atTop)
  have hschNext := tendsto_of_norm_sub_tendsto_zero hconv (hforward.comp hmono.tendsto_atTop)
  have hiterNext := tendsto_of_norm_sub_tendsto_zero hschNext ((hgapRev.comp hsuc).comp hmono.tendsto_atTop)
  have hpMem := (transport_closed a b).mem_of_tendsto hsch
    (Eventually.of_forall fun n => hmem (subseq n))
  have hpValue : obj.value p = valueLimit :=
    tendsto_nhds_unique ((obj.continuous_value.tendsto p).comp hsch) (hlimit.comp hmono.tendsto_atTop)
  refine ⟨⟨hpMem, ?_⟩, hpValue⟩
  intro q hq
  have hobj := (obj.continuous_grad.tendsto p).comp hconv
  have hmove : Tendsto (fun n => run.iterates (subseq n + 1) - run.iterates (subseq n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hiterNext.sub hconv
  have hv := (hobj.add (tendsto_const_nhds (x := γ) |>.smul hmove)).neg
  have hw := (tendsto_const_nhds (x := q)).sub hschNext
  have hleft : Tendsto
      (fun n => ⟪-(obj.grad (run.iterates (subseq n)) +
        γ • (run.iterates (subseq n + 1) - run.iterates (subseq n))), q - shadow (subseq n + 1)⟫_ℝ)
      atTop (𝓝 ⟪-obj.grad p, q - p⟫_ℝ) := by
    simpa only [Function.comp_apply, smul_zero, add_zero] using hv.inner (𝕜 := ℝ) hw
  have hright : Tendsto (fun n => normalError * run.tolerance (subseq n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hε.tendsto_atTop_zero.comp hmono.tendsto_atTop).const_mul normalError
  have hle := le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall fun n => hnormal (subseq n) q hq)
  simpa only [inner_neg_left, neg_nonpos] using hle

end GWIPG
