module

public import GWIPG.Projection
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

section NonnegativeImage

variable {δ E : Type*} [Fintype δ] [NormedAddCommGroup E] [NormedSpace ℝ E]

private def nonnegativeImage (B : EuclideanSpace ℝ δ →L[ℝ] E) : Set E :=
  {r | (nonnegativeFibre B r).Nonempty}

omit [Fintype δ] in
private theorem zero_mem_nonnegativeImage (B : EuclideanSpace ℝ δ →L[ℝ] E) :
    0 ∈ nonnegativeImage B := ⟨0, fun _ => le_rfl, map_zero B⟩

omit [Fintype δ] in
private theorem nonnegativeImage_smul (B : EuclideanSpace ℝ δ →L[ℝ] E) {r : E}
    (hr : r ∈ nonnegativeImage B) {c : ℝ} (hc : 0 ≤ c) :
    c • r ∈ nonnegativeImage B := by
  obtain ⟨p, hp, hBp⟩ := hr
  refine ⟨c • p, fun i => mul_nonneg hc (hp i), ?_⟩
  rw [map_smul, hBp]

omit [Fintype δ] in
private theorem nonnegativeImage_convex (B : EuclideanSpace ℝ δ →L[ℝ] E) :
    Convex ℝ (nonnegativeImage B) := by
  intro r hr s hs a b ha hb _
  obtain ⟨p, hp, hBp⟩ := hr
  obtain ⟨q, hq, hBq⟩ := hs
  refine ⟨a • p + b • q, fun i => add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)), ?_⟩
  rw [map_add, map_smul, map_smul, hBp, hBq]

/-- 用式 (B.2) 控制最小范数原像，得到非负正交锥的线性像是闭集。 -/
private theorem nonnegativeImage_closed (B : EuclideanSpace ℝ δ →L[ℝ] E) :
    IsClosed (nonnegativeImage B) := by
  apply isSeqClosed_iff_isClosed.1
  intro x r hx hxr
  have hproj (n : ℕ) : ∃ p, ProjectionOn (nonnegativeFibre B (x n)) 0 p :=
    ProjectionOn.exists_projection (hx n) (nonnegativeFibre_closed B _) (nonnegativeFibre_convex B _) 0
  choose p hp using hproj
  obtain ⟨K, hK, hbound⟩ := projection_lipschitz_rhs B
  have hc : CauchySeq p := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hxr.cauchySeq) (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    exact (hbound (hp m) (hp n)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hK).1 hd)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q, fun i => ?_, ?_⟩
  · have hqi := ((PiLp.continuous_apply 2 (fun _ : δ => ℝ) i).tendsto q).comp hq
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hqi
      (Eventually.of_forall fun n => (hp n).1.1 i)
  · exact tendsto_nhds_unique ((B.continuous.tendsto q).comp hq)
      (hxr.congr fun n => (hp n).1.2.symm)

end NonnegativeImage

section NormalMultipliers

variable {α β : Type*} [Fintype α] [Fintype β]
local notation "V" => EuclideanSpace ℝ α
local notation "W" => EuclideanSpace ℝ β
local notation "Coeff" => EuclideanSpace ℝ (β ⊕ (β ⊕ α))

private def multiplierPart (c : Coeff) : W :=
  WithLp.toLp 2 fun j => c (.inl j) - c (.inr (.inl j))

private def slackPart (p : V) (c : Coeff) : V :=
  WithLp.toLp 2 fun i => if p i = 0 then c (.inr (.inr i)) else 0

private def normalMap (A : V →L[ℝ] W) (p : V) : Coeff →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => A.adjoint (multiplierPart c) - slackPart p c
      map_add' := by
        intro c d
        have h1 : multiplierPart (c + d) = multiplierPart c + multiplierPart d := by
          ext j
          change (c (.inl j) + d (.inl j)) - (c (.inr (.inl j)) + d (.inr (.inl j))) =
            (c (.inl j) - c (.inr (.inl j))) + (d (.inl j) - d (.inr (.inl j)))
          ring
        have h2 : slackPart p (c + d) = slackPart p c + slackPart p d := by
          ext i
          by_cases hi : p i = 0 <;> simp [slackPart, hi]
        rw [h1, h2, map_add]
        abel
      map_smul' := by
        intro t c
        have h1 : multiplierPart (t • c) = t • multiplierPart c := by
          ext j
          change t * c (.inl j) - t * c (.inr (.inl j)) =
            t * (c (.inl j) - c (.inr (.inl j)))
          ring
        have h2 : slackPart p (t • c) = t • slackPart p c := by
          ext i
          by_cases hi : p i = 0 <;> simp [slackPart, hi]
        rw [RingHom.id_apply, h1, h2, map_smul, smul_sub] }

private theorem adjoint_sub_mem_normalImage (A : V →L[ℝ] W) (p : V) (y : W) (s : V)
    (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, p i ≠ 0 → s i = 0) :
    A.adjoint y - s ∈ nonnegativeImage (normalMap A p) := by
  let c : Coeff := WithLp.toLp 2 (Sum.elim (fun j => max (y j) 0)
    (Sum.elim (fun j => max (-y j) 0) (fun i => s i)))
  have hc (i : β ⊕ (β ⊕ α)) : 0 ≤ c i := by
    rcases i with j | (j | i)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hs i
  have hmul : multiplierPart c = y := by
    ext j
    change max (y j) 0 - max (-y j) 0 = y j
    by_cases hj : 0 ≤ y j
    · simp [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]
    · have hle : y j ≤ 0 := le_of_not_ge hj
      simp [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
  have hslack : slackPart p c = s := by
    ext i
    change (if p i = 0 then s i else 0) = s i
    by_cases hi : p i = 0
    · simp [hi]
    · simp [hi, hz i hi]
  refine ⟨c, hc, ?_⟩
  change A.adjoint (multiplierPart c) - slackPart p c = A.adjoint y - s
  rw [hmul, hslack]

/-- 非负线性纤维的投影具有等式乘子和只支撑在零坐标上的非负松弛量。 -/
theorem ProjectionOn.exists_normal_multipliers {A : V →L[ℝ] W} {r : W} {z p : V}
    (hp : ProjectionOn (nonnegativeFibre A r) z p) :
    ∃ y : W, ∃ s : V, z - p = A.adjoint y - s ∧
      (∀ i, 0 ≤ s i) ∧ (∀ i, p i ≠ 0 → s i = 0) := by
  classical
  let B := normalMap A p
  let C := nonnegativeImage B
  let v := z - p
  have hmem : v ∈ C := by
    by_contra hnot
    have hzero : (0 : V) ∈ C := zero_mem_nonnegativeImage B
    obtain ⟨q, hq⟩ := ProjectionOn.exists_projection ⟨0, hzero⟩
      (nonnegativeImage_closed B) (nonnegativeImage_convex B) v
    let d := v - q
    have hq2 : (2 : ℝ) • q ∈ C := nonnegativeImage_smul B hq.1 (by norm_num)
    have horth : ⟪d, q⟫_ℝ = 0 := by
      have h0 : ⟪d, 0 - q⟫_ℝ ≤ 0 := hq.2 0 hzero
      have h2 : ⟪d, (2 : ℝ) • q - q⟫_ℝ ≤ 0 := hq.2 _ hq2
      exact le_antisymm (by simpa only [two_smul, add_sub_cancel_right] using h2)
        (by simpa only [zero_sub, inner_neg_right, neg_nonpos] using h0)
    have hpolar (w : V) (hw : w ∈ C) : ⟪d, w⟫_ℝ ≤ 0 := by
      have hn : ⟪d, w - q⟫_ℝ ≤ 0 := hq.2 w hw
      simpa only [inner_sub_right, horth, sub_zero] using hn
    have hAd : A d = 0 := by
      have hy : A.adjoint (A d) ∈ C := by
        simpa only [sub_zero] using adjoint_sub_mem_normalImage A p (A d) 0
          (fun _ => le_rfl) (fun _ _ => rfl)
      have hn := hpolar _ hy
      rw [A.adjoint_inner_right, real_inner_self_eq_norm_sq] at hn
      have hs : ‖A d‖ ^ 2 = 0 := le_antisymm hn (sq_nonneg _)
      simpa using hs
    have hinward (i : α) (hi : p i = 0) : 0 ≤ d i := by
      let s : V := EuclideanSpace.single i 1
      have hsn (j : α) : 0 ≤ s j := by
        by_cases h : j = i <;> simp [s, EuclideanSpace.single, h]
      have hsz (j : α) (hj : p j ≠ 0) : s j = 0 := by
        have h : j ≠ i := by rintro rfl; exact hj hi
        simp [s, EuclideanSpace.single, h]
      have hv : -s ∈ C := by
        simpa only [map_zero, zero_sub] using adjoint_sub_mem_normalImage A p 0 s hsn hsz
      have hs : ⟪d, -EuclideanSpace.single i 1⟫_ℝ ≤ 0 := hpolar _ hv
      rw [inner_neg_right, EuclideanSpace.inner_single_right] at hs
      simpa using hs
    obtain ⟨t, ht, htfeas⟩ := exists_nonnegative_step hp.1.1 hinward
    have hfeas : p + t • d ∈ nonnegativeFibre A r := ⟨htfeas, by
      rw [map_add, map_smul, hAd, smul_zero, add_zero, hp.1.2]⟩
    have hd : ⟪v, (p + t • d) - p⟫_ℝ ≤ 0 := hp.2 _ hfeas
    rw [add_sub_cancel_left, real_inner_smul_right] at hd
    have hvd : ⟪v, d⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right hd ht
    have hdd : ⟪d, d⟫_ℝ ≤ 0 := by
      change ⟪d, v - q⟫_ℝ ≤ 0
      rw [inner_sub_right, horth, sub_zero, real_inner_comm v d]
      exact hvd
    rw [real_inner_self_eq_norm_sq] at hdd
    have hsq : ‖d‖ ^ 2 = 0 := le_antisymm hdd (sq_nonneg _)
    have hd0 : d = 0 := by simpa using hsq
    exact hnot (by rw [sub_eq_zero.mp hd0]; exact hq.1)
  obtain ⟨c, hcn, hc⟩ := hmem
  refine ⟨multiplierPart c, slackPart p c, hc.symm, ?_, ?_⟩
  · intro i
    change 0 ≤ if p i = 0 then c (.inr (.inr i)) else 0
    split
    · exact hcn _
    · exact le_rfl
  · intro i hi
    change (if p i = 0 then c (.inr (.inr i)) else 0) = 0
    simp [hi]

end NormalMultipliers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ}

/-- 精确欧氏投影可以用式 (2.1) 的正部和某个对偶向量表示。 -/
theorem exactProjection_eq_positivePart (hne : (transport a b).Nonempty) (z : Plan ι κ) :
    ∃ y : Marginals ι κ, positivePart (marginalMap.adjoint y + z) = exactProjection hne z := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let p := exactProjection hne z
  have hp := exactProjection_spec hne z
  rw [transport_eq_fibre a b] at hp
  obtain ⟨y, s, heq, hs, hz⟩ := hp.exists_normal_multipliers
  change z - p = A.adjoint y - s at heq
  refine ⟨-y, ?_⟩
  have hsplit : A.adjoint (-y) + z = p - s := by
    calc
      A.adjoint (-y) + z = -A.adjoint y + ((z - p) + p) := by rw [map_neg, sub_add_cancel]
      _ = _ := by rw [heq]; abel
  change positivePart (A.adjoint (-y) + z) = p
  rw [hsplit]
  ext i
  change max (p i - s i) 0 = p i
  by_cases hi : p i = 0
  · rw [hi, max_eq_right]
    exact sub_nonpos.mpr (hs i)
  · rw [hz i hi, sub_zero, max_eq_left (hp.1.1 i)]

/-- 式 (2.5) 的投影对偶目标。 -/
def projectionDualValue (a : ι → ℝ) (b : κ → ℝ) (z : Plan ι κ) (y : Marginals ι κ) : ℝ :=
  ‖positivePart (marginalMap.adjoint y + z)‖ ^ 2 / 2 - ⟪packMarginals a b, y⟫_ℝ

theorem positivePart_sq_support (w p : Plan ι κ) (hp : Nonnegative p) :
    ⟪p, w⟫_ℝ - ‖p‖ ^ 2 / 2 ≤ ‖positivePart w‖ ^ 2 / 2 := by
  have hle : ⟪p, w⟫_ℝ ≤ ⟪p, positivePart w⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Real.inner_apply, positivePart_apply]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left (w i) 0) (hp i)
  have heq := norm_sub_sq_real p (positivePart w)
  linarith only [hle, heq, sq_nonneg ‖p - positivePart w‖]

theorem inner_positivePart_eq_sq (w : Plan ι κ) :
    ⟪positivePart w, w⟫_ℝ = ‖positivePart w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply, positivePart_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 ≤ w i
  · rw [max_eq_left hi]
  · simp [max_eq_right (le_of_not_ge hi)]

/-- 将边际等式对偶化，保留非负正交锥作为原变量的定义域。 -/
def projectionLagrangian (a : ι → ℝ) (b : κ → ℝ) (z : Plan ι κ)
    (y : Marginals ι κ) (p : Plan ι κ) : ℝ :=
  ‖p - z‖ ^ 2 / 2 - ⟪marginalMap p - packMarginals a b, y⟫_ℝ

/-- 在非负锥上消去原变量后，拉格朗日对偶值等于常数减式 (2.5)。 -/
theorem projectionLagrangian_min (a : ι → ℝ) (b : κ → ℝ) (z : Plan ι κ)
    (y : Marginals ι κ) :
    let p := positivePart (marginalMap.adjoint y + z)
    IsMinOn (projectionLagrangian a b z y) {q | Nonnegative q} p ∧
      projectionLagrangian a b z y p = ‖z‖ ^ 2 / 2 - projectionDualValue a b z y := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let r := packMarginals a b
  let w := A.adjoint y + z
  let p := positivePart w
  have hsplit (q : Plan ι κ) :
      projectionLagrangian a b z y q =
        ‖z‖ ^ 2 / 2 + ⟪r, y⟫_ℝ - (⟪q, w⟫_ℝ - ‖q‖ ^ 2 / 2) := by
    change ‖q - z‖ ^ 2 / 2 - ⟪A q - r, y⟫_ℝ = _
    rw [norm_sub_sq_real q z, inner_sub_left, show w = A.adjoint y + z from rfl,
      inner_add_right, A.adjoint_inner_right]
    ring
  change IsMinOn (projectionLagrangian a b z y) {q | Nonnegative q} p ∧ _
  have heq : ⟪p, w⟫_ℝ = ‖p‖ ^ 2 := inner_positivePart_eq_sq w
  constructor
  · intro q hq
    change projectionLagrangian a b z y p ≤ projectionLagrangian a b z y q
    rw [hsplit, hsplit, heq]
    linarith only [positivePart_sq_support w q hq]
  · change projectionLagrangian a b z y p = ‖z‖ ^ 2 / 2 - (‖p‖ ^ 2 / 2 - ⟪r, y⟫_ℝ)
    rw [hsplit, heq]
    ring

/-- 式 (2.5) 取得最小值，且可用同一个对偶向量恢复精确投影。 -/
theorem projectionDual_attains (hne : (transport a b).Nonempty) (z : Plan ι κ) :
    ∃ y : Marginals ι κ, IsMinOn (projectionDualValue a b z) Set.univ y ∧
      positivePart (marginalMap.adjoint y + z) = exactProjection hne z := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let p := exactProjection hne z
  let r := packMarginals a b
  have hp : p ∈ transport a b := (exactProjection_spec hne z).1
  have hAp : A p = r := (mem_transport_iff.mp hp).2
  obtain ⟨y, hy⟩ := exactProjection_eq_positivePart hne z
  have hinner (u : Marginals ι κ) : ⟪p, A.adjoint u + z⟫_ℝ = ⟪r, u⟫_ℝ + ⟪p, z⟫_ℝ := by
    rw [inner_add_right, A.adjoint_inner_right, hAp]
  have hy' : positivePart (A.adjoint y + z) = p := hy
  have hvalue : projectionDualValue a b z y = ⟪p, z⟫_ℝ - ‖p‖ ^ 2 / 2 := by
    have h := inner_positivePart_eq_sq (A.adjoint y + z)
    rw [hy', hinner y] at h
    change ‖positivePart (A.adjoint y + z)‖ ^ 2 / 2 - ⟪r, y⟫_ℝ = _
    rw [hy']
    linarith only [h]
  refine ⟨y, fun u _ => ?_, hy⟩
  change projectionDualValue a b z y ≤ projectionDualValue a b z u
  rw [hvalue]
  have h := positivePart_sq_support (A.adjoint u + z) p hp.1
  rw [hinner u] at h
  change ⟪p, z⟫_ℝ - ‖p‖ ^ 2 / 2 ≤ ‖positivePart (A.adjoint u + z)‖ ^ 2 / 2 - ⟪r, u⟫_ℝ
  linarith only [h]

end GWIPG
