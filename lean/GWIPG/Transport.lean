module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators

namespace GWIPG

abbrev Plan (ι κ : Type*) := EuclideanSpace ℝ (ι × κ)
abbrev Marginals (ι κ : Type*) := EuclideanSpace ℝ (ι ⊕ κ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Nonnegative (p : Plan ι κ) : Prop := ∀ ij, 0 ≤ p ij

def rowSum (p : Plan ι κ) (i : ι) : ℝ := ∑ j, p (i, j)
def colSum (p : Plan ι κ) (j : κ) : ℝ := ∑ i, p (i, j)
def mass (p : Plan ι κ) : ℝ := ∑ ij, p ij

theorem mass_eq_sum_rows (p : Plan ι κ) : mass p = ∑ i, rowSum p i :=
  Fintype.sum_prod_type _

theorem mass_eq_sum_cols (p : Plan ι κ) : mass p = ∑ j, colSum p j := by
  rw [mass_eq_sum_rows]
  exact Finset.sum_comm

def transport (a : ι → ℝ) (b : κ → ℝ) : Set (Plan ι κ) :=
  {p | Nonnegative p ∧ (∀ i, rowSum p i = a i) ∧ (∀ j, colSum p j = b j)}

def packMarginals (a : ι → ℝ) (b : κ → ℝ) : Marginals ι κ :=
  WithLp.toLp 2 (Sum.elim a b)

def marginalMap : Plan ι κ →L[ℝ] Marginals ι κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => packMarginals (rowSum p) (colSum p)
      map_add' := by
        intro p q
        ext (i | j)
        · exact Finset.sum_add_distrib
        · exact Finset.sum_add_distrib
      map_smul' := by
        intro c p
        ext (i | j)
        · exact (Finset.mul_sum _ _ _).symm
        · exact (Finset.mul_sum _ _ _).symm }

theorem mem_transport_iff {a : ι → ℝ} {b : κ → ℝ} {p : Plan ι κ} :
    p ∈ transport a b ↔ Nonnegative p ∧ marginalMap p = packMarginals a b := by
  constructor
  · rintro ⟨hp, hr, hc⟩
    refine ⟨hp, ?_⟩
    ext (i | j)
    · exact hr i
    · exact hc j
  · rintro ⟨hp, hab⟩
    exact ⟨hp, fun i => congrArg (fun r : Marginals ι κ => r (.inl i)) hab,
      fun j => congrArg (fun r : Marginals ι κ => r (.inr j)) hab⟩

theorem transport_closed (a : ι → ℝ) (b : κ → ℝ) : IsClosed (transport a b) := by
  have hset : transport a b =
      (⋂ ij : ι × κ, {p : Plan ι κ | 0 ≤ p ij}) ∩
        marginalMap ⁻¹' {packMarginals a b} := by
    ext p
    simp [mem_transport_iff, Nonnegative]
  rw [hset]
  exact (isClosed_iInter fun ij =>
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι × κ => ℝ) ij)).inter
    (isClosed_singleton.preimage marginalMap.continuous)

theorem norm_le_sum_abs {α : Type*} [Fintype α] (p : EuclideanSpace ℝ α) :
    ‖p‖ ≤ ∑ i, |p i| := by
  classical
  have hcoord : p = ∑ i, EuclideanSpace.single i (p i) := by
    ext i
    simp [EuclideanSpace.single]
  calc
    ‖p‖ = ‖∑ i, EuclideanSpace.single i (p i)‖ := congrArg norm hcoord
    _ ≤ ∑ i, ‖EuclideanSpace.single i (p i)‖ := norm_sum_le _ _
    _ = ∑ i, |p i| := by simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

theorem norm_le_one_of_mem_transport {a : ι → ℝ} {b : κ → ℝ} {p : Plan ι κ}
    (ha : ∑ i, a i = 1) (hp : p ∈ transport a b) : ‖p‖ ≤ 1 := by
  have hm : mass p = 1 := by
    rw [mass_eq_sum_rows, ← ha]
    exact Finset.sum_congr rfl fun i _ => hp.2.1 i
  calc
    ‖p‖ ≤ ∑ ij, |p ij| := norm_le_sum_abs p
    _ = mass p := Finset.sum_congr rfl fun ij _ => abs_of_nonneg (hp.1 ij)
    _ = 1 := hm

theorem transport_compact {a : ι → ℝ} (b : κ → ℝ) (ha : ∑ i, a i = 1) :
    IsCompact (transport a b) := by
  refine (isCompact_closedBall (0 : Plan ι κ) 1).of_isClosed_subset
    (transport_closed a b) ?_
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_one_of_mem_transport ha hp

private def trimScale (s target : ℝ) : ℝ := if s ≤ target then 1 else target / s

private theorem trimScale_bounds {s target : ℝ} (ht : 0 ≤ target) :
    0 ≤ trimScale s target ∧ trimScale s target ≤ 1 := by
  by_cases h : s ≤ target
  · simp [trimScale, h]
  · have hs : 0 < s := ht.trans_lt (lt_of_not_ge h)
    simp only [trimScale, ite_eq_right h]
    exact ⟨div_nonneg ht hs.le, (div_le_one hs).2 (lt_of_not_ge h).le⟩

private theorem trimScale_mul {s target : ℝ} (ht : 0 ≤ target) :
    trimScale s target * s = min s target := by
  by_cases h : s ≤ target
  · simp [trimScale, h]
  · have hs : 0 < s := ht.trans_lt (lt_of_not_ge h)
    rw [trimScale, ite_eq_right h, div_mul_cancel₀ _ hs.ne', min_eq_right (lt_of_not_ge h).le]

private def trimRows (a : ι → ℝ) (p : Plan ι κ) : Plan ι κ :=
  WithLp.toLp 2 fun (i, j) => trimScale (rowSum p i) (a i) * p (i, j)

private def trimCols (b : κ → ℝ) (p : Plan ι κ) : Plan ι κ :=
  WithLp.toLp 2 fun (i, j) => trimScale (colSum p j) (b j) * p (i, j)

omit [Fintype ι] in
private theorem trimRows_rowSum (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (p : Plan ι κ) (i : ι) :
    rowSum (trimRows a p) i = min (rowSum p i) (a i) := by
  change (∑ j, trimScale (rowSum p i) (a i) * p (i, j)) = _
  rw [← Finset.mul_sum, ← rowSum, trimScale_mul (ha i)]

omit [Fintype κ] in
private theorem trimCols_colSum (b : κ → ℝ) (hb : ∀ j, 0 ≤ b j) (p : Plan ι κ) (j : κ) :
    colSum (trimCols b p) j = min (colSum p j) (b j) := by
  change (∑ i, trimScale (colSum p j) (b j) * p (i, j)) = _
  rw [← Finset.mul_sum, ← colSum, trimScale_mul (hb j)]

omit [Fintype ι] in
private theorem trimRows_entry (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {p : Plan ι κ}
    (hp : Nonnegative p) (ij : ι × κ) : 0 ≤ trimRows a p ij ∧ trimRows a p ij ≤ p ij := by
  obtain ⟨hlo, hhi⟩ := trimScale_bounds (s := rowSum p ij.1) (ha ij.1)
  exact ⟨mul_nonneg hlo (hp ij), mul_le_of_le_one_left (hp ij) hhi⟩

omit [Fintype κ] in
private theorem trimCols_entry (b : κ → ℝ) (hb : ∀ j, 0 ≤ b j) {p : Plan ι κ}
    (hp : Nonnegative p) (ij : ι × κ) : 0 ≤ trimCols b p ij ∧ trimCols b p ij ≤ p ij := by
  obtain ⟨hlo, hhi⟩ := trimScale_bounds (s := colSum p ij.2) (hb ij.2)
  exact ⟨mul_nonneg hlo (hp ij), mul_le_of_le_one_left (hp ij) hhi⟩

private theorem fill_deficit {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    {deficit : ℝ} (hs : ∑ i, f i = deficit) (i : α) : f i / deficit * deficit = f i := by
  classical
  by_cases hzero : deficit = 0
  · have hle : f i ≤ ∑ j, f j :=
      Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    have hfi : f i = 0 := le_antisymm (hle.trans_eq (hs.trans hzero)) (hf i)
    simp [hzero, hfi]
  · exact div_mul_cancel₀ _ hzero

/-- 论文 v2 引理 A.1 的逐项 ℓ₁ 误差界。先裁剪两组边际，再用秩一修正补齐缺额。 -/
theorem repair_marginals_l1 {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ht : ∑ i, a i = ∑ j, b j)
    {p : Plan ι κ} (hp : Nonnegative p) :
    ∃ q ∈ transport a b, (∑ ij, |p ij - q ij|) ≤
      2 * ((∑ i, |a i - rowSum p i|) + ∑ j, |b j - colSum p j|) := by
  let rows := trimRows a p
  let clipped := trimCols b rows
  have hrows : ∀ ij, 0 ≤ rows ij ∧ rows ij ≤ p ij := trimRows_entry a ha hp
  have hclip : ∀ ij, 0 ≤ clipped ij ∧ clipped ij ≤ rows ij :=
    trimCols_entry b hb fun ij => (hrows ij).1
  have hrow (i : ι) : rowSum clipped i ≤ a i := calc
    rowSum clipped i ≤ rowSum rows i := Finset.sum_le_sum fun j _ => (hclip (i, j)).2
    _ = min (rowSum p i) (a i) := trimRows_rowSum a ha p i
    _ ≤ a i := min_le_right _ _
  have hcol (j : κ) : colSum clipped j ≤ b j :=
    (trimCols_colSum b hb rows j).le.trans (min_le_right _ _)
  let rowDeficit (i : ι) := a i - rowSum clipped i
  let colDeficit (j : κ) := b j - colSum clipped j
  let deficit := (∑ i, a i) - mass clipped
  have hrd (i : ι) : 0 ≤ rowDeficit i := sub_nonneg.mpr (hrow i)
  have hcd (j : κ) : 0 ≤ colDeficit j := sub_nonneg.mpr (hcol j)
  have hrMass : ∑ i, rowDeficit i = deficit := by
    simp only [rowDeficit, Finset.sum_sub_distrib, deficit, mass_eq_sum_rows]
  have hcMass : ∑ j, colDeficit j = deficit := by
    simp only [colDeficit, Finset.sum_sub_distrib, deficit, mass_eq_sum_cols, ht]
  have hd : 0 ≤ deficit := hrMass ▸ Finset.sum_nonneg (fun i _ => hrd i)
  let q : Plan ι κ := WithLp.toLp 2 fun (i, j) =>
    clipped (i, j) + rowDeficit i * colDeficit j / deficit
  have hq (ij : ι × κ) : clipped ij ≤ q ij :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (hrd ij.1) (hcd ij.2)) hd)
  have hqr (i : ι) : rowSum q i = a i := by
    change (∑ j, (clipped (i, j) + rowDeficit i * colDeficit j / deficit)) = _
    rw [Finset.sum_add_distrib]
    simp_rw [mul_div_right_comm (rowDeficit i)]
    rw [← Finset.mul_sum, hcMass, fill_deficit rowDeficit hrd hrMass, ← rowSum]
    simp [rowDeficit]
  have hqc (j : κ) : colSum q j = b j := by
    change (∑ i, (clipped (i, j) + rowDeficit i * colDeficit j / deficit)) = _
    rw [Finset.sum_add_distrib]
    simp_rw [mul_comm (rowDeficit _) (colDeficit j), mul_div_right_comm (colDeficit j)]
    rw [← Finset.mul_sum, hrMass, fill_deficit colDeficit hcd hcMass, ← colSum]
    simp [colDeficit]
  have hqMass : mass q = ∑ i, a i := by simp only [mass_eq_sum_rows, hqr]
  have hrowError : 2 * (mass p - mass rows) + (mass q - mass p) =
      ∑ i, |a i - rowSum p i| := by
    rw [hqMass, mass_eq_sum_rows p, mass_eq_sum_rows rows, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change 2 * (rowSum p i - rowSum (trimRows a p) i) + (a i - rowSum p i) = _
    rw [trimRows_rowSum a ha]
    by_cases h : rowSum p i ≤ a i
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have hle := (lt_of_not_ge h).le
      rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
  have hcolError : mass rows - mass clipped ≤ ∑ j, |b j - colSum p j| := by
    rw [mass_eq_sum_cols rows, mass_eq_sum_cols clipped, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    change colSum rows j - colSum (trimCols b rows) j ≤ _
    rw [trimCols_colSum b hb]
    by_cases h : colSum rows j ≤ b j
    · simpa only [min_eq_left h, sub_self] using abs_nonneg (b j - colSum p j)
    · rw [min_eq_right (lt_of_not_ge h).le]
      have hle : colSum rows j ≤ colSum p j := Finset.sum_le_sum fun i _ => (hrows (i, j)).2
      linarith [neg_le_abs (b j - colSum p j)]
  refine ⟨q, ⟨fun ij => (hclip ij).1.trans (hq ij), hqr, hqc⟩, ?_⟩
  have herr : (∑ ij, |p ij - q ij|) ≤ (mass p - mass clipped) + (mass q - mass clipped) := by
    simp only [mass, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ij _ => abs_le.mpr ⟨?_, ?_⟩
    · linarith [(hclip ij).2.trans (hrows ij).2]
    · linarith [hq ij]
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun i _ =>
    abs_nonneg (a i - rowSum p i)]

theorem sum_abs_le_sqrt_card_mul_norm {α : Type*} [Fintype α] (v : EuclideanSpace ℝ α) :
    ∑ i, |v i| ≤ Real.sqrt (Fintype.card α) * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  simpa only [Finset.card_univ, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|))

/-- 论文 v2 引理 A.1 的 Frobenius 距离界。 -/
theorem repair_marginals {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ht : ∑ i, a i = ∑ j, b j)
    {p : Plan ι κ} (hp : Nonnegative p) :
    ∃ q ∈ transport a b, ‖p - q‖ ≤
      2 * Real.sqrt (Fintype.card ι + Fintype.card κ) * ‖marginalMap p - packMarginals a b‖ := by
  obtain ⟨q, hq, herror⟩ := repair_marginals_l1 ha hb ht hp
  have hresidual := sum_abs_le_sqrt_card_mul_norm (marginalMap p - packMarginals a b)
  rw [Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add] at hresidual
  change (∑ i, |rowSum p i - a i|) + (∑ j, |colSum p j - b j|) ≤ _ at hresidual
  simp_rw [abs_sub_comm (rowSum p _) (a _), abs_sub_comm (colSum p _) (b _)] at hresidual
  refine ⟨q, hq, ?_⟩
  calc
    ‖p - q‖ ≤ ∑ ij, |p ij - q ij| := norm_le_sum_abs (p - q)
    _ ≤ 2 * ((∑ i, |a i - rowSum p i|) + ∑ j, |b j - colSum p j|) := herror
    _ ≤ 2 * Real.sqrt (Fintype.card ι + Fintype.card κ) *
        ‖marginalMap p - packMarginals a b‖ := by linarith

end GWIPG
