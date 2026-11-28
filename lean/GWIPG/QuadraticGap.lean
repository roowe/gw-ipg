module

public import GWIPG.Projection
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

variable {α F : Type*} [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ α

def quadraticValue (G : V →L[ℝ] V) (p : V) : ℝ := ⟪G p, p⟫_ℝ / 2

def positiveSupport (p : V) : Finset α := by
  classical
  exact Finset.univ.filter (fun i => 0 < p i)

theorem mem_positiveSupport {p : V} {i : α} : i ∈ positiveSupport p ↔ 0 < p i := by
  classical
  simp [positiveSupport]

theorem eventually_positiveSupport_subset (q : V) :
    ∀ᶠ p in 𝓝 q, positiveSupport q ⊆ positiveSupport p := by
  have hcoord (i : α) : ∀ᶠ p in 𝓝 q, i ∈ positiveSupport q → i ∈ positiveSupport p := by
    by_cases hi : i ∈ positiveSupport q
    · have hp := (PiLp.continuous_apply 2 (fun _ : α => ℝ) i).tendsto q
      filter_upwards [hp.eventually (Ioi_mem_nhds (mem_positiveSupport.mp hi))] with p hp _
      exact mem_positiveSupport.mpr hp
    · exact Eventually.of_forall (fun _ h => (hi h).elim)
  exact (eventually_all.2 hcoord).mono fun _ hp _ hi => hp _ hi

def faceDirections (A : V →L[ℝ] F) (s : Finset α) : Submodule ℝ V where
  carrier := {u | A u = 0 ∧ ∀ i ∉ s, u i = 0}
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨by rw [map_add, hu, hv, add_zero],
      fun i hi => by simp only [PiLp.add_apply, hu' i hi, hv' i hi, add_zero]⟩
  smul_mem' := by
    rintro t u ⟨hu, hu'⟩
    exact ⟨by rw [map_smul, hu, smul_zero], fun i hi => by simp only [PiLp.smul_apply, hu' i hi, smul_zero]⟩

def activeFaceGradient (A : V →L[ℝ] F) (g : V → V) (p : V) : V :=
  (faceDirections A (positiveSupport p)).starProjection (g p)

/-- 法向量在正支撑集的可行切方向上的分量为零。 -/
theorem ProjectionOn.projected_normal_eq_zero {A : V →L[ℝ] F} {r : F} {z p : V}
    (hp : ProjectionOn (nonnegativeFibre A r) z p) :
    (faceDirections A (positiveSupport p)).starProjection (z - p) = 0 := by
  let W := faceDirections A (positiveSupport p)
  have hle (u : V) (hu : u ∈ W) : ⟪z - p, u⟫_ℝ ≤ 0 := by
    have hu' : A u = 0 ∧ ∀ i ∉ positiveSupport p, u i = 0 := hu
    obtain ⟨t, ht, hnn⟩ := exists_nonnegative_step hp.1.1 (u := u) (fun i hi =>
      (hu'.2 i (by simp [mem_positiveSupport, hi])).symm.le)
    have hq : p + t • u ∈ nonnegativeFibre A r := ⟨hnn, by
      rw [map_add, map_smul, hu'.1, smul_zero, add_zero, hp.1.2]⟩
    have h := hp.2 _ hq
    simp only [add_sub_cancel_left, real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h ht
  let u := W.starProjection (z - p)
  have hu : u ∈ W := W.starProjection_apply_mem _
  have hinner : ⟪z - p, u⟫_ℝ = 0 := by
    refine le_antisymm (hle u hu) ?_
    simpa only [inner_neg_right, neg_nonpos] using hle (-u) (W.neg_mem hu)
  have hz := Submodule.starProjection_inner_eq_zero (z - p) u hu
  change ⟪z - p - u, u⟫_ℝ = 0 at hz
  rw [inner_sub_left, hinner, zero_sub, neg_eq_zero] at hz
  change u = 0
  simpa using hz

private theorem exists_symmetric_quadratic_bound (M : V →L[ℝ] V)
    (hM : M.toLinearMap.IsSymmetric) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |⟪M x, x⟫_ℝ| ≤ K * ‖M x‖ ^ 2 := by
  let ker := M.toLinearMap.ker
  obtain ⟨K, hK, hbound⟩ := exists_norm_bound_on_cone M
    (Submodule.isClosed_of_finiteDimensional kerᗮ)
    (fun u hu t _ => kerᗮ.smul_mem t hu)
    (by
      intro u hu hzero
      have hself := (ker.mem_orthogonal' u).1 hu u (LinearMap.mem_ker.mpr hzero)
      simpa using hself)
  refine ⟨K, hK, fun x => ?_⟩
  let u := ker.starProjection x
  let v := kerᗮ.starProjection x
  have hu : u ∈ ker := ker.starProjection_apply_mem x
  have hv : v ∈ kerᗮ := kerᗮ.starProjection_apply_mem x
  have hzero : M u = 0 := LinearMap.mem_ker.mp hu
  have hdec : u + v = x := Submodule.starProjection_add_starProjection_orthogonal x
  have hMv : M x = M v := by
    calc
      M x = M (u + v) := congrArg M hdec.symm
      _ = M v := by rw [map_add, hzero, zero_add]
  have horth : ⟪M x, u⟫_ℝ = 0 := by
    have hsym : ⟪M x, u⟫_ℝ = ⟪x, M u⟫_ℝ := hM x u
    rw [hsym, hzero, inner_zero_right]
  have hrec : ⟪M x, x⟫_ℝ = ⟪M x, v⟫_ℝ := by
    calc
      ⟪M x, x⟫_ℝ = ⟪M x, u + v⟫_ℝ := congrArg (inner ℝ (M x)) hdec.symm
      _ = _ := by rw [inner_add_right, horth, zero_add]
  rw [hrec]
  calc
    |⟪M x, v⟫_ℝ| ≤ ‖M x‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖M x‖ * (K * ‖M v‖) := mul_le_mul_of_nonneg_left (hbound v hv) (norm_nonneg _)
    _ = _ := by rw [← hMv]; ring

private theorem exists_face_quadratic_bound (G : V →L[ℝ] V)
    (hG : G.toLinearMap.IsSymmetric) (W : Submodule ℝ V) :
    ∃ K : ℝ, 0 < K ∧ ∀ p q, p - q ∈ W → W.starProjection (G q) = 0 →
      |quadraticValue G p - quadraticValue G q| ≤ K * ‖W.starProjection (G p)‖ ^ 2 := by
  let P := W.starProjection
  let M := P.comp (G.comp P)
  have hM : M.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪P (G (P x)), y⟫_ℝ = ⟪x, P (G (P y))⟫_ℝ
    calc
      _ = ⟪G (P x), P y⟫_ℝ := W.inner_starProjection_left_eq_right _ _
      _ = ⟪P x, G (P y)⟫_ℝ := hG (P x) (P y)
      _ = _ := W.inner_starProjection_left_eq_right _ _
  obtain ⟨K, hK, hbound⟩ := exists_symmetric_quadratic_bound M hM
  refine ⟨K / 2, by positivity, fun p q hd hcrit => ?_⟩
  let d := p - q
  have hPd : P d = d := W.starProjection_eq_self_iff.mpr hd
  have horth : ⟪G q, d⟫_ℝ = 0 := by
    have h := Submodule.starProjection_inner_eq_zero (G q) d hd
    simpa only [hcrit, sub_zero] using h
  have hval : quadraticValue G p - quadraticValue G q = ⟪M d, d⟫_ℝ / 2 := by
    change ⟪G p, p⟫_ℝ / 2 - ⟪G q, q⟫_ℝ / 2 = ⟪P (G (P d)), d⟫_ℝ / 2
    have hprojected : ⟪P (G (P d)), d⟫_ℝ = ⟪G d, d⟫_ℝ :=
      calc
        _ = ⟪G (P d), P d⟫_ℝ := W.inner_starProjection_left_eq_right _ _
        _ = _ := by rw [hPd]
    rw [hprojected]
    have hcross : ⟪G p, q⟫_ℝ = ⟪G q, p⟫_ℝ :=
      (hG p q).trans (real_inner_comm (G q) p)
    simp only [d, map_sub, inner_sub_left, inner_sub_right] at horth ⊢
    linarith
  have hMd : M d = P (G p) := by
    change P (G (P d)) = P (G p)
    rw [hPd]
    change P (G (p - q)) = P (G p)
    rw [map_sub, map_sub, show P (G q) = 0 from hcrit, sub_zero]
  rw [hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (hbound d) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [hMd]
  ring

/-- 非负纤维上的局部二次函数值界。 -/
theorem locally_quadratic_gap (A : V →L[ℝ] F) (G : V →L[ℝ] V)
    (hG : G.toLinearMap.IsSymmetric) {r : F} {q : V} (hq : q ∈ nonnegativeFibre A r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 q, p ∈ nonnegativeFibre A r →
      |quadraticValue G p - quadraticValue G q| ≤ K * ‖activeFaceGradient A G p‖ ^ 2 := by
  classical
  have heach (s : Finset α) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 q, p - q ∈ faceDirections A s →
      |quadraticValue G p - quadraticValue G q| ≤ C * ‖(faceDirections A s).starProjection (G p)‖ ^ 2 := by
    let W := faceDirections A s
    let n (p : V) := ‖W.starProjection (G p)‖
    change ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 q, p - q ∈ W →
      |quadraticValue G p - quadraticValue G q| ≤ C * n p ^ 2
    by_cases hzero : W.starProjection (G q) = 0
    · obtain ⟨C, hC, hbound⟩ := exists_face_quadratic_bound G hG W
      exact ⟨C, hC, Eventually.of_forall fun p hp => hbound p q hp hzero⟩
    · have hpos : 0 < n q := norm_pos_iff.mpr hzero
      have hhalf : 0 < n q / 2 := half_pos hpos
      have hn : Continuous n := (W.starProjection.continuous.comp G.continuous).norm
      have hv : Continuous (fun p => |quadraticValue G p - quadraticValue G q|) :=
        (((G.continuous.inner continuous_id).div_const 2).sub continuous_const).abs
      have hsmall := (hv.tendsto q).eventually_lt_const (show
        |quadraticValue G q - quadraticValue G q| < 1 by simp)
      refine ⟨1 / (n q / 2) ^ 2, by positivity, ?_⟩
      filter_upwards [hsmall, (hn.tendsto q).eventually_const_lt (half_lt_self hpos)] with p hp hn _
      calc
        _ ≤ 1 := hp.le
        _ = (n q / 2) ^ 2 / (n q / 2) ^ 2 := (div_self (by positivity)).symm
        _ ≤ n p ^ 2 / (n q / 2) ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hhalf.le hn.le 2) (sq_nonneg _)
        _ = _ := by ring
  choose C _ hC using heach
  obtain ⟨upper, hupper⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 upper, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_all.2 hC, eventually_positiveSupport_subset q] with p hp hsup hfeas
  let s := positiveSupport p
  have hd : p - q ∈ faceDirections A s := ⟨by simp [map_sub, hfeas.2, hq.2], fun i hi => by
    have hpi := le_antisymm (le_of_not_gt (fun h => hi (mem_positiveSupport.mpr h))) (hfeas.1 i)
    have hqi := le_antisymm (le_of_not_gt (fun h => hi (hsup (mem_positiveSupport.mpr h)))) (hq.1 i)
    simp only [PiLp.sub_apply, hpi, hqi, sub_zero]⟩
  exact (hp s hd).trans (mul_le_mul_of_nonneg_right
    ((hupper (Set.mem_range_self s)).trans (le_max_right _ _)) (sq_nonneg _))

private theorem limit_on_recurring_support (A : V →L[ℝ] F) (G : V →L[ℝ] V)
    {r : F} {x : ℕ → V} {l : ℝ} {s : Finset α}
    (hcompact : IsCompact (nonnegativeFibre A r))
    (hx : ∀ k, x k ∈ nonnegativeFibre A r)
    (hval : Tendsto (fun k => quadraticValue G (x k)) atTop (𝓝 l))
    (hgrad : Tendsto (fun k => ‖activeFaceGradient A G (x k)‖) atTop (𝓝 0))
    (hfreq : ∃ᶠ k in atTop, positiveSupport (x k) = s) :
    ∃ q ∈ nonnegativeFibre A r, (∀ i ∉ s, q i = 0) ∧
      quadraticValue G q = l ∧ (faceDirections A s).starProjection (G q) = 0 := by
  obtain ⟨f, hf, hfs⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨q, hq, g, hg, hconv⟩ := hcompact.isSeqCompact (x := x ∘ f) (fun k => hx (f k))
  let subseq := f ∘ g
  have hs : StrictMono subseq := hf.comp hg
  have hsub : Tendsto (x ∘ subseq) atTop (𝓝 q) := hconv
  have hsupport (k : ℕ) : positiveSupport (x (subseq k)) = s := hfs (g k)
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro i hi
    have hz (k : ℕ) : x (subseq k) i = 0 := by
      have hnot : i ∉ positiveSupport (x (subseq k)) := by rw [hsupport]; exact hi
      exact le_antisymm (le_of_not_gt (fun h => hnot (mem_positiveSupport.mpr h))) ((hx _).1 i)
    have h₁ := ((PiLp.continuous_apply 2 (fun _ : α => ℝ) i).tendsto q).comp hsub
    exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr fun k => (hz k).symm)
  · have hc : Continuous (quadraticValue G) := (G.continuous.inner continuous_id).div_const 2
    exact tendsto_nhds_unique ((hc.tendsto q).comp hsub) (hval.comp hs.tendsto_atTop)
  · let P := (faceDirections A s).starProjection
    have hc : Continuous (fun p => ‖P (G p)‖) := (P.continuous.comp G.continuous).norm
    apply norm_eq_zero.mp
    refine tendsto_nhds_unique ((hc.tendsto q).comp hsub) ?_
    exact (hgrad.comp hs.tendsto_atTop).congr fun k => by
      change ‖(faceDirections A (positiveSupport (x (subseq k)))).starProjection (G (x (subseq k)))‖ =
        ‖P (G (x (subseq k)))‖
      rw [hsupport]

/-- 可行序列上的二次 KL 估计。对反复出现的支撑集，可选出一个投影梯度为零的极限点。
支撑集只有有限种，因此足够晚的迭代可用同一个常数。 -/
theorem eventually_quadratic_gap (A : V →L[ℝ] F) (G : V →L[ℝ] V)
    (hG : G.toLinearMap.IsSymmetric) {r : F} {x : ℕ → V} {l : ℝ}
    (hcompact : IsCompact (nonnegativeFibre A r))
    (hx : ∀ k, x k ∈ nonnegativeFibre A r)
    (hval : Tendsto (fun k => quadraticValue G (x k)) atTop (𝓝 l))
    (hgrad : Tendsto (fun k => ‖activeFaceGradient A G (x k)‖) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop,
      |quadraticValue G (x k) - l| ≤ K * ‖activeFaceGradient A G (x k)‖ ^ 2 := by
  classical
  let good (s : Finset α) := ∃ q ∈ nonnegativeFibre A r, (∀ i ∉ s, q i = 0) ∧
    quadraticValue G q = l ∧ (faceDirections A s).starProjection (G q) = 0
  have heach (s : Finset α) : ∀ᶠ k in atTop, positiveSupport (x k) = s → good s := by
    by_cases h : good s
    · exact Eventually.of_forall fun _ _ => h
    · have hnf : ¬∃ᶠ k in atTop, positiveSupport (x k) = s :=
        fun hs => h (limit_on_recurring_support A G hcompact hx hval hgrad hs)
      exact (not_frequently.1 hnf).mono fun _ hn he => (hn he).elim
  have hgood : ∀ᶠ k in atTop, good (positiveSupport (x k)) :=
    (eventually_all.2 heach).mono fun k h => h _ rfl
  have hw (s : Finset α) := exists_face_quadratic_bound G hG (faceDirections A s)
  choose c _ hc using hw
  obtain ⟨upper, hupper⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 upper, zero_lt_one.trans_le (le_max_left _ _), hgood.mono ?_⟩
  intro k hk
  let s := positiveSupport (x k)
  obtain ⟨q, hq, hz, hqval, hqgrad⟩ := hk
  have hdir : x k - q ∈ faceDirections A s := ⟨by simp [map_sub, (hx k).2, hq.2], fun i hi => by
    have hxi : x k i = 0 :=
      le_antisymm (le_of_not_gt (fun h => hi (mem_positiveSupport.mpr h))) ((hx k).1 i)
    simp only [PiLp.sub_apply, hxi, hz i hi, sub_self]⟩
  have hgap := hc s (x k) q hdir hqgrad
  rw [hqval] at hgap
  exact hgap.trans (mul_le_mul_of_nonneg_right
    ((hupper (Set.mem_range_self s)).trans (le_max_right _ _)) (sq_nonneg _))

end GWIPG
