module

public import GWIPG.Convergence
public import GWIPG.Projection

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

def squareTail (ε : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, ε (i + k) ^ 2

theorem squareTail_nonneg (ε : ℕ → ℝ) (k : ℕ) : 0 ≤ squareTail ε k :=
  tsum_nonneg fun _ => sq_nonneg _

theorem squareTail_succ {ε : ℕ → ℝ} (hε : Summable (fun k => ε k ^ 2)) (k : ℕ) :
    squareTail ε k = ε k ^ 2 + squareTail ε (k + 1) := by
  have ht := ((summable_nat_add_iff k).2 hε).tsum_eq_zero_add
  simpa only [squareTail, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 k] using ht

theorem squareTail_tendsto_zero (ε : ℕ → ℝ) : Tendsto (squareTail ε) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun k => ε k ^ 2)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

theorem Run.projectionCenter_scaled (run : Run a b obj γ) (hγ : 0 < γ)
    (hne : (transport a b).Nonempty) (k : ℕ) :
    γ • (run.projectionCenter k - run.exactShadow hne k) =
      -(obj.grad (run.iterates k) + γ • (run.exactShadow hne k - run.iterates k)) := by
  simp only [Run.projectionCenter, smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  abel

theorem Run.exactShadow_normal (run : Run a b obj γ) (hγ : 0 < γ)
    (hne : (transport a b).Nonempty) (k : ℕ) {q : Plan ι κ} (hq : q ∈ transport a b) :
    ⟪-(obj.grad (run.iterates k) + γ • (run.exactShadow hne k - run.iterates k)),
      q - run.exactShadow hne k⟫_ℝ ≤ 0 := by
  rw [← run.projectionCenter_scaled hγ hne k, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hγ.le ((run.exactShadow_spec hne k).2 q hq)

private theorem Run.exactShadow_cost_comparison (run : Run a b obj γ) (hγ : 0 < γ)
    (hne : (transport a b).Nonempty) (k : ℕ) {q : Plan ι κ} (hq : q ∈ transport a b) :
    obj.value (run.exactShadow hne k) - obj.value q ≤
      -(γ / 2) * ‖run.exactShadow hne k - q‖ ^ 2 -
      (γ - obj.L) / 2 * ‖run.exactShadow hne k - run.iterates k‖ ^ 2 +
      (γ + obj.L) / 2 * ‖q - run.iterates k‖ ^ 2 := by
  let x := run.iterates k
  let p := run.exactShadow hne k
  have hn : ⟪-(obj.grad x + γ • (p - x)), q - p⟫_ℝ ≤ 0 := run.exactShadow_normal hγ hne k hq
  rw [inner_neg_left, inner_add_left, real_inner_smul_left] at hn
  have hnorm : ‖q - x‖ ^ 2 =
      ‖p - x‖ ^ 2 + 2 * ⟪p - x, q - p⟫_ℝ + ‖p - q‖ ^ 2 := by
    rw [show q - x = (p - x) + (q - p) by abel, norm_add_sq_real, norm_sub_rev q p]
  have hinner :
      ⟪obj.grad x, p - x⟫_ℝ - ⟪obj.grad x, q - x⟫_ℝ = -⟪obj.grad x, q - p⟫_ℝ := by
    simp only [inner_sub_right]
    ring
  have hupper := (abs_le.mp (obj.taylor_bound x p)).2
  have hlower := (abs_le.mp (obj.taylor_bound x q)).1
  change obj.value p - obj.value q ≤
    -(γ / 2) * ‖p - q‖ ^ 2 - (γ - obj.L) / 2 * ‖p - x‖ ^ 2 + (γ + obj.L) / 2 * ‖q - x‖ ^ 2
  nlinarith only [hupper, hlower, hn, hinner, congrArg (γ * ·) hnorm]

def Run.exactEnergy (run : Run a b obj γ) (hne : (transport a b).Nonempty) (ω : ℝ) (k : ℕ) : ℝ :=
  obj.value (run.exactShadow hne k) + γ * ω ^ 2 * squareTail run.tolerance k

/-- 定理 2.2(1)，写成第 k 与第 k+1 个精确投影点之间的下降界。 -/
theorem Run.exactShadow_descent (run : Run a b obj γ) (hγ : obj.L < γ)
    (hne : (transport a b).Nonempty) {ω : ℝ} (hω : 0 < ω)
    (herror : ∀ k, ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤ ω * run.tolerance k)
    (k : ℕ) :
    (γ - obj.L) / 2 *
        (‖run.exactShadow hne (k + 1) - run.exactShadow hne k‖ ^ 2 +
          ‖run.exactShadow hne (k + 1) - run.iterates (k + 1)‖ ^ 2) ≤
      obj.value (run.exactShadow hne k) - obj.value (run.exactShadow hne (k + 1)) +
        γ * ω ^ 2 * run.tolerance k ^ 2 := by
  have hγpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  let p := run.exactShadow hne (k + 1)
  let q := run.exactShadow hne k
  let x := run.iterates (k + 1)
  have h := run.exactShadow_cost_comparison hγpos hne (k + 1) (run.exactShadow_spec hne k).1
  change obj.value p - obj.value q ≤
    -(γ / 2) * ‖p - q‖ ^ 2 - (γ - obj.L) / 2 * ‖p - x‖ ^ 2 + (γ + obj.L) / 2 * ‖q - x‖ ^ 2 at h
  have hclose : ‖q - x‖ ≤ ω * run.tolerance k := by rw [norm_sub_rev]; exact herror k
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hω.le (run.tolerance_nonnegative k))).2 hclose
  rw [mul_pow] at hsq
  have hbound := mul_le_mul_of_nonneg_left hsq hγpos.le
  have hLq := mul_le_mul_of_nonneg_right hγ.le (sq_nonneg ‖q - x‖)
  have hLp := mul_nonneg obj.L_nonneg (sq_nonneg ‖p - q‖)
  change (γ - obj.L) / 2 * (‖p - q‖ ^ 2 + ‖p - x‖ ^ 2) ≤
    obj.value q - obj.value p + γ * ω ^ 2 * run.tolerance k ^ 2
  nlinarith only [h, hbound, hLq, hLp]

/-- 仅用误差可求和得到的精确投影序列性质。 -/
structure ExactShadowAnalysis (run : Run a b obj γ) (hne : (transport a b).Nonempty)
    (ω valueLimit : ℝ) : Prop where
  bounded : Bornology.IsBounded (Set.range (run.exactShadow hne))
  energy_lower : ∀ k, valueLimit ≤ run.exactEnergy hne ω k
  energy_descent : ∀ k, (γ - obj.L) / 2 *
    (‖run.exactShadow hne (k + 1) - run.exactShadow hne k‖ ^ 2 +
      ‖run.exactShadow hne (k + 1) - run.iterates (k + 1)‖ ^ 2) ≤
    run.exactEnergy hne ω k - run.exactEnergy hne ω (k + 1)
  cost_tendsto : Tendsto (fun k => obj.value (run.exactShadow hne k)) atTop (𝓝 valueLimit)
  same_index_gap_tendsto :
    Tendsto (fun k => ‖run.exactShadow hne k - run.iterates k‖) atTop (𝓝 0)
  same_accumulation_points : ∀ p,
    AccumulationPoint (run.exactShadow hne) p ↔ AccumulationPoint run.iterates p
  accumulation_stationary : ∀ p, AccumulationPoint (run.exactShadow hne) p →
    Stationary a b obj p ∧ obj.value p = valueLimit

/-- 定理 2.2(2) 和式 (C.3) 的修正能量下降界。 -/
theorem Run.exactShadow_analysis (run : Run a b obj γ) (hγ : obj.L < γ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haMass : ∑ i, a i = 1) (hbMass : ∑ j, b j = 1)
    (hε : Summable run.tolerance) (hne : (transport a b).Nonempty) {ω : ℝ} (hω : 0 < ω)
    (herror : ∀ k, ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤ ω * run.tolerance k) :
    ∃ valueLimit, ExactShadowAnalysis run hne ω valueLimit := by
  let P := run.exactShadow hne
  let E := run.exactEnergy hne ω
  let c := (γ - obj.L) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hγpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  have hεsq := summable_sq hε run.tolerance_nonnegative
  have hdesc (k : ℕ) : c * (‖P (k + 1) - P k‖ ^ 2 + ‖P (k + 1) - run.iterates (k + 1)‖ ^ 2) ≤
      E k - E (k + 1) := by
    have heq : E k - E (k + 1) = obj.value (P k) - obj.value (P (k + 1)) +
        γ * ω ^ 2 * run.tolerance k ^ 2 := by
      dsimp only [E, Run.exactEnergy, P]
      rw [squareTail_succ hεsq k]
      ring
    rw [heq]
    exact run.exactShadow_descent hγ hne hω herror k
  have hanti : Antitone E := antitone_nat_of_succ_le fun k =>
    sub_nonneg.mp ((mul_nonneg hc.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hdesc k))
  have hcompact := transport_compact b haMass
  have hmem (k : ℕ) : P k ∈ transport a b := (run.exactShadow_spec hne k).1
  have hbounded : Bornology.IsBounded (Set.range P) :=
    hcompact.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hmem k)
  obtain ⟨lower, hlower⟩ := hcompact.bddBelow_image obj.continuous_value.continuousOn
  have hEbound : BddBelow (Set.range E) := by
    refine ⟨lower, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hbelow : lower ≤ obj.value (P k) := hlower ⟨P k, hmem k, rfl⟩
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hγpos.le (sq_nonneg ω)) (squareTail_nonneg _ _)))
  let valueLimit := ⨅ k : ℕ, E k
  have hE : Tendsto E atTop (𝓝 valueLimit) := tendsto_atTop_ciInf hanti hEbound
  have hF : Tendsto (fun k => obj.value (P k)) atTop (𝓝 valueLimit) := by
    have ht := (squareTail_tendsto_zero run.tolerance).const_mul (γ * ω ^ 2)
    simpa only [E, Run.exactEnergy, add_sub_cancel_right, mul_zero, sub_zero] using hE.sub ht
  have hsuc : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hupper : Tendsto (fun k => E k - E (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hE.sub (hE.comp hsuc)
  have hgap : Tendsto (fun k => ‖P k - run.iterates k‖) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1
      (tendsto_of_scaled_square_bound hc (fun _ => norm_nonneg _) hupper (fun k => ?_))
    have ht := mul_nonneg hc.le (sq_nonneg ‖P (k + 1) - P k‖)
    linarith only [hdesc k, ht, mul_add c (‖P (k + 1) - P k‖ ^ 2) (‖P (k + 1) - run.iterates (k + 1)‖ ^ 2)]
  have hgapRev : Tendsto (fun k => ‖run.iterates k - P k‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using hgap
  have hsame (p : Plan ι κ) : AccumulationPoint P p ↔ AccumulationPoint run.iterates p := by
    constructor
    · rintro ⟨subseq, hmono, hconv⟩
      exact ⟨subseq, hmono, tendsto_of_norm_sub_tendsto_zero hconv (hgapRev.comp hmono.tendsto_atTop)⟩
    · rintro ⟨subseq, hmono, hconv⟩
      exact ⟨subseq, hmono, tendsto_of_norm_sub_tendsto_zero hconv (hgap.comp hmono.tendsto_atTop)⟩
  obtain ⟨shadow, fstar, h21⟩ := theorem_2_1 run hγ ha hb haMass hbMass hε
  refine ⟨valueLimit, ⟨hbounded, hanti.le_of_tendsto hE, hdesc, hF, hgap, hsame, ?_⟩⟩
  intro p hp
  have hstat := (h21.accumulation_stationary p ((hsame p).1 hp)).1
  obtain ⟨subseq, hmono, hconv⟩ := hp
  exact ⟨hstat, tendsto_nhds_unique ((obj.continuous_value.tendsto p).comp hconv) (hF.comp hmono.tendsto_atTop)⟩

end GWIPG
