module

public import GWIPG.Iteration
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

/-- 凸集上欧氏投影的变分不等式刻画。 -/
def ProjectionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (center point : E) : Prop :=
  point ∈ C ∧ ∀ q ∈ C, ⟪center - point, q - point⟫_ℝ ≤ 0

theorem ProjectionOn.exists_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (z : E) : ∃ p, ProjectionOn C z p := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv z
  exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hconv hp).1 hmin⟩

theorem ProjectionOn.norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z p q : E} (hp : ProjectionOn C z p) (hq : q ∈ C) :
    ‖p - z‖ ^ 2 + ‖q - p‖ ^ 2 ≤ ‖q - z‖ ^ 2 := by
  rw [norm_sub_rev p z, norm_sub_rev q z, norm_sub_rev q p,
    show z - q = (z - p) + (p - q) by abel, norm_add_sq_real]
  have h := hp.2 q hq
  rw [show p - q = -(q - p) by simp, inner_neg_right]
  linarith

theorem ProjectionOn.minimizes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z p : E} (hp : ProjectionOn C z p) :
    IsMinOn (fun q => ‖q - z‖ ^ 2 / 2) C p :=
  fun q hq => by
    dsimp
    linarith [hp.norm_sq_le hq, sq_nonneg ‖q - p‖]

theorem ProjectionOn.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z p q : E} (hp : ProjectionOn C z p) (hq : ProjectionOn C z q) : p = q := by
  have h1 := hp.norm_sq_le hq.1
  have h2 := hq.norm_sq_le hp.1
  have hsq : ‖p - q‖ ^ 2 = 0 := by linarith [sq_nonneg ‖p - q‖, sq_nonneg ‖q - p‖]
  exact sub_eq_zero.mp (by simpa using hsq)

/-- 闭锥与核只在原点相交时，线性像的范数在锥上控制原向量的范数。 -/
theorem exists_norm_bound_on_cone {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {C : Set E} (hclosed : IsClosed C)
    (hscale : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hker : ∀ x ∈ C, A x = 0 → x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ C, ‖x‖ ≤ K * ‖A x‖ := by
  let unit := Metric.sphere (0 : E) 1 ∩ C
  have hcompact : IsCompact unit := (isCompact_sphere (0 : E) 1).inter_right hclosed
  have hunit (x : E) (hx : x ∈ C) (hx0 : x ≠ 0) : ‖x‖⁻¹ • x ∈ unit := by
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨?_, hscale x hx _ (inv_nonneg.mpr hn.le)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  by_cases hne : unit.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn hne A.continuous.norm.continuousOn
    have hu0 : u ≠ 0 := by
      have hnorm : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu.1
      intro h
      simp [h] at hnorm
    have hAu : 0 < ‖A u‖ := norm_pos_iff.mpr (fun h => hu0 (hker u hu.2 h))
    refine ⟨‖A u‖⁻¹, inv_pos.mpr hAu, ?_⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hl : ‖A u‖ ≤ ‖A (‖x‖⁻¹ • x)‖ := hmin (hunit x hx hx0)
    rw [map_smul, norm_smul_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_eq_div] at hl
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hAu).2 (by simpa only [mul_comm] using (le_div_iff₀ hn).1 hl)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    have hx0 : x = 0 := by
      by_contra h
      exact hne ⟨_, hunit x hx h⟩
    simp [hx0]

section Fibres

variable {α F : Type*} [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ α

def nonnegativeFibre (A : V →L[ℝ] F) (r : F) : Set V :=
  {p | (∀ i, 0 ≤ p i) ∧ A p = r}

omit [Fintype α] in
theorem nonnegativeFibre_closed (A : V →L[ℝ] F) (r : F) :
    IsClosed (nonnegativeFibre A r) := by
  have hset : nonnegativeFibre A r = (⋂ i : α, {p : V | 0 ≤ p i}) ∩ A ⁻¹' {r} := by
    ext p
    simp [nonnegativeFibre]
  rw [hset]
  exact (isClosed_iInter fun i => isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : α => ℝ) i)).inter (isClosed_singleton.preimage A.continuous)

omit [Fintype α] in
theorem nonnegativeFibre_convex (A : V →L[ℝ] F) (r : F) : Convex ℝ (nonnegativeFibre A r) := by
  intro p hp q hq c d hc hd hsum
  show (∀ i, 0 ≤ (c • p + d • q) i) ∧ A (c • p + d • q) = r
  refine ⟨fun i => add_nonneg (mul_nonneg hc (hp.1 i)) (mul_nonneg hd (hq.1 i)), ?_⟩
  rw [map_add, map_smul, map_smul, hp.2, hq.2, ← add_smul, hsum, one_smul]

/-- 在零坐标处指向非负半轴的方向允许一个正的可行步长。 -/
theorem exists_nonnegative_step {p u : V} (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, p i = 0 → 0 ≤ u i) : ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ (p + t • u) i := by
  let _ : (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hall : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), ∀ i, 0 ≤ p i + t * u i := by
    refine eventually_all.2 fun i => ?_
    by_cases hpi : p i = 0
    · exact hpos.mono fun t ht => by simpa only [hpi, zero_add] using mul_nonneg ht.le (hu i hpi)
    · have hc : Continuous (fun t : ℝ => p i + t * u i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h0 : (0 : ℝ) < p i + 0 * u i := by simpa using lt_of_le_of_ne (hp i) (Ne.symm hpi)
      exact ((continuousAt_const.eventually_lt hc.continuousAt h0).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => h.le
  exact (hpos.and hall).exists

private def signCone (pos neg : Finset α) : Set V :=
  {u | (∀ i ∉ pos, u i ≤ 0) ∧ (∀ i ∉ neg, 0 ≤ u i)}

omit [Fintype α] in
private theorem signCone_closed (pos neg : Finset α) : IsClosed (signCone pos neg) := by
  have hset : signCone pos neg =
      (⋂ i : {i : α // i ∉ pos}, {u : V | u i.1 ≤ 0}) ∩
      (⋂ i : {i : α // i ∉ neg}, {u : V | 0 ≤ u i.1}) := by
    ext u
    simp [signCone, Subtype.forall]
  rw [hset]
  exact (isClosed_iInter fun i : {i : α // i ∉ pos} => isClosed_le
    (PiLp.continuous_apply 2 (fun _ : α => ℝ) i.1) continuous_const).inter
    (isClosed_iInter fun i : {i : α // i ∉ neg} => isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : α => ℝ) i.1))

private theorem exists_uniform_sign_bound (A : V →L[ℝ] F) :
    ∃ K : ℝ, 0 < K ∧ ∀ (pos neg : Finset α),
      (∀ u ∈ signCone pos neg, A u = 0 → u = 0) →
        ∀ u ∈ signCone pos neg, ‖u‖ ≤ K * ‖A u‖ := by
  classical
  let keys := {s : Finset α × Finset α // ∀ u ∈ signCone s.1 s.2, A u = 0 → u = 0}
  have hkeys (s : keys) : ∃ c : ℝ, 0 < c ∧
      ∀ u ∈ signCone s.1.1 s.1.2, ‖u‖ ≤ c * ‖A u‖ := by
    refine exists_norm_bound_on_cone A (signCone_closed _ _) ?_ s.2
    intro u hu t ht
    exact ⟨fun i hi => mul_nonpos_of_nonneg_of_nonpos ht (hu.1 i hi),
      fun i hi => mul_nonneg ht (hu.2 i hi)⟩
  choose c _ hc using hkeys
  obtain ⟨bound, hbound⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 bound, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro pos neg hker u hu
  let key : keys := ⟨(pos, neg), hker⟩
  have hcle : c key ≤ max 1 bound := (hbound (Set.mem_range_self key)).trans (le_max_right _ _)
  exact (hc key u hu).trans (mul_le_mul_of_nonneg_right hcle (norm_nonneg _))

private theorem projection_difference_inner_nonpos (A : V →L[ℝ] F) {z p q : V} {r s : F}
    (hp : ProjectionOn (nonnegativeFibre A r) z p) (hq : ProjectionOn (nonnegativeFibre A s) z q)
    {u : V} (hker : A u = 0)
    (hpos : ∀ i, 0 < u i → q i < p i) (hneg : ∀ i, u i < 0 → p i < q i) :
    ⟪p - q, u⟫_ℝ ≤ 0 := by
  obtain ⟨t, ht, hpin⟩ := exists_nonnegative_step (u := -u) hp.1.1 (by
    intro i hpi
    change 0 ≤ -u i
    by_contra! hn
    have h := hpos i (by linarith)
    linarith [hp.1.1 i, hq.1.1 i])
  obtain ⟨v, hv, hqin⟩ := exists_nonnegative_step hq.1.1 (by
    intro i hqi
    by_contra! hn
    have h := hneg i hn
    linarith [hp.1.1 i, hq.1.1 i])
  have hp' : p + t • (-u) ∈ nonnegativeFibre A r := ⟨hpin, by
    rw [map_add, map_smul, map_neg, hker, neg_zero, smul_zero, add_zero, hp.1.2]⟩
  have hq' : q + v • u ∈ nonnegativeFibre A s := ⟨hqin, by
    rw [map_add, map_smul, hker, smul_zero, add_zero, hq.1.2]⟩
  have h1 := hp.2 _ hp'
  have h2 := hq.2 _ hq'
  simp only [add_sub_cancel_left, real_inner_smul_right, inner_neg_right] at h1 h2
  have h₁ : 0 ≤ ⟪z - p, u⟫_ℝ :=
    neg_nonpos.mp (nonpos_of_mul_nonpos_right h1 ht)
  have h₂ : ⟪z - q, u⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right h2 hv
  simp only [inner_sub_left] at h₁ h₂ ⊢
  linarith

/-- 式 (B.2) 的右端项敏感性界。若差向量的符号锥内存在非零核方向，
沿该方向作可行扰动会与两次投影的变分不等式矛盾。 -/
theorem projection_lipschitz_rhs (A : V →L[ℝ] F) :
    ∃ K : ℝ, 0 < K ∧ ∀ {z p q : V} {r s : F},
      ProjectionOn (nonnegativeFibre A r) z p → ProjectionOn (nonnegativeFibre A s) z q →
        ‖p - q‖ ≤ K * ‖r - s‖ := by
  classical
  obtain ⟨K, hK, hbound⟩ := exists_uniform_sign_bound A
  refine ⟨K, hK, ?_⟩
  intro z p q r s hp hq
  let pos := Finset.univ.filter (fun i : α => q i < p i)
  let neg := Finset.univ.filter (fun i : α => p i < q i)
  have hcone (u : V) (hu : u ∈ signCone pos neg) (huk : A u = 0) : u = 0 := by
    have hpos (i : α) (hi : 0 < u i) : q i < p i := by
      by_contra h
      exact (not_lt_of_ge (hu.1 i (by simpa [pos] using h))) hi
    have hneg (i : α) (hi : u i < 0) : p i < q i := by
      by_contra h
      exact (not_lt_of_ge (hu.2 i (by simpa [neg] using h))) hi
    have hinner := projection_difference_inner_nonpos A hp hq huk hpos hneg
    by_contra hu0
    have hnz : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu0 (by ext i; exact h i)
    have hterm (i : α) (hi : u i ≠ 0) : 0 < (p i - q i) * u i := by
      rcases lt_or_gt_of_ne hi with hn | hp'
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hneg i hn)) hn
      · exact mul_pos (sub_pos.mpr (hpos i hp')) hp'
    have hsum : 0 < ⟪p - q, u⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply, PiLp.sub_apply]
      refine Finset.sum_pos' (fun i _ => ?_) ?_
      · by_cases hi : u i = 0
        · simp [hi]
        · exact (hterm i hi).le
      · obtain ⟨i, hi⟩ := hnz
        exact ⟨i, Finset.mem_univ _, hterm i hi⟩
    exact (not_lt_of_ge hinner) hsum
  have hd : p - q ∈ signCone pos neg := by
    exact ⟨fun i hi => sub_nonpos.mpr (le_of_not_gt (by simpa [pos] using hi)),
      fun i hi => sub_nonneg.mpr (le_of_not_gt (by simpa [neg] using hi))⟩
  have h := hbound pos neg hcone (p - q) hd
  rw [map_sub, hp.1.2, hq.1.2] at h
  exact h

end Fibres

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem transport_eq_fibre (a : ι → ℝ) (b : κ → ℝ) :
    transport a b = nonnegativeFibre marginalMap (packMarginals a b) :=
  Set.ext fun _ => mem_transport_iff

theorem transport_nonempty {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hm : ∑ i, a i = ∑ j, b j) :
    (transport a b).Nonempty := by
  obtain ⟨p, hp, _⟩ := repair_marginals ha hb hm (p := 0) (fun _ => le_rfl)
  exact ⟨p, hp⟩

def exactProjection {a : ι → ℝ} {b : κ → ℝ} (hne : (transport a b).Nonempty) (z : Plan ι κ) :
    Plan ι κ :=
  (ProjectionOn.exists_projection hne (transport_closed a b)
    (transport_eq_fibre a b ▸ nonnegativeFibre_convex marginalMap (packMarginals a b)) z).choose

theorem exactProjection_spec {a : ι → ℝ} {b : κ → ℝ} (hne : (transport a b).Nonempty)
    (z : Plan ι κ) : ProjectionOn (transport a b) z (exactProjection hne z) :=
  (ProjectionOn.exists_projection hne (transport_closed a b)
    (transport_eq_fibre a b ▸ nonnegativeFibre_convex marginalMap (packMarginals a b)) z).choose_spec

theorem positivePart_projection_on_fibre (z : Plan ι κ) (y : Marginals ι κ) :
    let p := positivePart (marginalMap.adjoint y + z)
    ProjectionOn (nonnegativeFibre marginalMap (marginalMap p)) z p := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let w := A.adjoint y + z
  let p := positivePart w
  change ProjectionOn (nonnegativeFibre A (A p)) z p
  refine ⟨⟨positivePart_nonnegative w, rfl⟩, fun q hq => ?_⟩
  have hzero : ⟪A.adjoint y, q - p⟫_ℝ = 0 := by
    rw [A.adjoint_inner_left, map_sub, hq.2, sub_self, inner_zero_right]
  have hbase := positivePart_inequality w q hq.1
  change ⟪p - w, p - q⟫_ℝ ≤ 0 at hbase
  rw [show p - w = -(z - p + A.adjoint y) by dsimp [w]; abel,
    show p - q = -(q - p) by simp, inner_neg_left, inner_neg_right, neg_neg,
    inner_add_left, hzero, add_zero] at hbase
  exact hbase

/-- 引理 B.1。误差常数对所有投影中心及对偶向量统一。 -/
theorem uniform_projection_error_bound (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : ι → ℝ} {b : κ → ℝ} (hne : (transport a b).Nonempty)
      (z : Plan ι κ) (y : Marginals ι κ),
      let p := positivePart (marginalMap.adjoint y + z)
      ‖p - exactProjection hne z‖ ≤ K * ‖marginalMap p - packMarginals a b‖ := by
  obtain ⟨K, hK, h⟩ := projection_lipschitz_rhs (marginalMap (ι := ι) (κ := κ))
  refine ⟨K, hK, ?_⟩
  intro a b hne z y
  have hp := positivePart_projection_on_fibre z y
  have hq := exactProjection_spec hne z
  rw [transport_eq_fibre a b] at hq
  exact h hp hq

variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

def Run.projectionCenter (run : Run a b obj γ) (k : ℕ) : Plan ι κ :=
  run.iterates k - γ⁻¹ • obj.grad (run.iterates k)

def Run.exactShadow (run : Run a b obj γ) (hne : (transport a b).Nonempty) (k : ℕ) : Plan ι κ :=
  exactProjection hne (run.projectionCenter k)

theorem Run.exactShadow_spec (run : Run a b obj γ) (hne : (transport a b).Nonempty) (k : ℕ) :
    ProjectionOn (transport a b) (run.projectionCenter k) (run.exactShadow hne k) :=
  exactProjection_spec hne _

/-- 命题 2.1 的边际残差界与容差界。 -/
theorem proposition_2_1 (run : Run a b obj γ) (hne : (transport a b).Nonempty) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ k,
      ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤
        ω * ‖marginalMap (run.iterates (k + 1)) - packMarginals a b‖ ∧
      ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤ ω * run.tolerance k := by
  obtain ⟨ω, hω, hbound⟩ := uniform_projection_error_bound ι κ
  refine ⟨ω, hω, fun k => ?_⟩
  have hstep : run.iterates (k + 1) =
      positivePart (marginalMap.adjoint (run.dual (k + 1)) + run.projectionCenter k) := by
    rw [run.step k, Run.projectionCenter, add_sub_assoc]
  have hfirst : ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤
      ω * ‖marginalMap (run.iterates (k + 1)) - packMarginals a b‖ := by
    rw [hstep]
    exact hbound hne _ _
  exact ⟨hfirst, hfirst.trans (mul_le_mul_of_nonneg_left
    (run.residual_le_initializedTolerance (k + 1)) hω.le)⟩

end GWIPG
