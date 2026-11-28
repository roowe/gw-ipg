module

public import GWIPG.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 式 (1.1) 取平方损失时的四重和。 -/
def squaredGWLoss (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (p : Plan ι κ) : ℝ :=
  ∑ ij, ∑ st, (cx ij.1 st.1 - cy ij.2 st.2) ^ 2 * p ij * p st

theorem squaredGWLoss_nonneg (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) {p : Plan ι κ}
    (hp : Nonnegative p) : 0 ≤ squaredGWLoss cx cy p :=
  Finset.sum_nonneg fun ij _ => Finset.sum_nonneg fun st _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hp ij)) (hp st)

/-- 附录 E.4 的离散分数换算，输入为平方欧氏距离矩阵。 -/
def sphereBenchmarkEstimate (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (p : Plan ι κ) : ℝ :=
  (squaredGWLoss cx cy p / 16) ^ (1 / 4 : ℝ)

theorem sphereBenchmarkEstimate_spec (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) {p : Plan ι κ}
    (hp : Nonnegative p) :
    0 ≤ sphereBenchmarkEstimate cx cy p ∧ sphereBenchmarkEstimate cx cy p ^ 4 = squaredGWLoss cx cy p / 16 := by
  have h := div_nonneg (squaredGWLoss_nonneg cx cy hp) (by norm_num : (0 : ℝ) ≤ 16)
  refine ⟨Real.rpow_nonneg h _, ?_⟩
  rw [sphereBenchmarkEstimate, ← Real.rpow_natCast, ← Real.rpow_mul h,
    show (1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def marginalSquareCost {α : Type*} [Fintype α] (c : Matrix α α ℝ) (a : α → ℝ) : ℝ :=
  ∑ i, ∑ j, (c i j) ^ 2 * a i * a j

private theorem sum_via_marginal {α : Type*} [Fintype α] (p : Plan ι κ)
    (index : ι × κ → α) (a : α → ℝ) (c : Matrix α α ℝ)
    (hm : ∀ w : α → ℝ, (∑ ij, w (index ij) * p ij) = ∑ i, w i * a i) :
    (∑ ij, ∑ st, (c (index ij) (index st)) ^ 2 * p ij * p st) = marginalSquareCost c a := by
  calc
    _ = ∑ ij, (∑ st, (c (index ij) (index st)) ^ 2 * p st) * p ij := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun st _ => by ring
    _ = ∑ ij, (∑ j, (c (index ij) j) ^ 2 * a j) * p ij := by
      exact Finset.sum_congr rfl fun ij _ =>
        congrArg (· * p ij) (hm fun j => (c (index ij) j) ^ 2)
    _ = ∑ i, (∑ j, (c i j) ^ 2 * a j) * a i := hm fun i => ∑ j, (c i j) ^ 2 * a j
    _ = marginalSquareCost c a := by
      unfold marginalSquareCost
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq ι] [DecidableEq κ]

/-- 固定边际后，式 (1.1) 等于两个边际常数加上两倍的式 (1.2)。 -/
theorem squaredGWLoss_eq_affine_objective {a : ι → ℝ} {b : κ → ℝ}
    (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (hx : cx.IsSymm) (hy : cy.IsSymm)
    {p : Plan ι κ} (hp : p ∈ transport a b) :
    squaredGWLoss cx cy p =
      marginalSquareCost cx a + marginalSquareCost cy b + 2 * (objective cx cy hx hy).value p := by
  have hrow (w : ι → ℝ) : (∑ ij : ι × κ, w ij.1 * p ij) = ∑ i, w i * a i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j, w i * p (i, j)) = w i * a i
    rw [← Finset.mul_sum, ← rowSum, hp.2.1 i]
  have hcol (w : κ → ℝ) : (∑ ij : ι × κ, w ij.2 * p ij) = ∑ j, w j * b j := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ i, w j * p (i, j)) = w j * b j
    rw [← Finset.mul_sum, ← colSum, hp.2.2 j]
  have hcross :
      (∑ ij, ∑ st, 2 * cx ij.1 st.1 * cy ij.2 st.2 * p ij * p st) =
        2 * ⟪gwOperator cx cy p, p⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    simp only [Real.inner_apply]
    refine Finset.sum_congr rfl fun ij _ => ?_
    change (∑ st, 2 * cx ij.1 st.1 * cy ij.2 st.2 * p ij * p st) =
      2 * ((∑ st, cx ij.1 st.1 * cy ij.2 st.2 * p st) * p ij)
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun st _ => by ring
  have hexpand (ij st : ι × κ) :
      (cx ij.1 st.1 - cy ij.2 st.2) ^ 2 * p ij * p st =
        (cx ij.1 st.1) ^ 2 * p ij * p st + (cy ij.2 st.2) ^ 2 * p ij * p st -
        2 * cx ij.1 st.1 * cy ij.2 st.2 * p ij * p st := by ring
  simp only [squaredGWLoss, hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_via_marginal p Prod.fst a cx hrow, sum_via_marginal p Prod.snd b cy hcol, hcross]
  change _ = marginalSquareCost cx a + marginalSquareCost cy b + 2 * -⟪gwOperator cx cy p, p⟫_ℝ
  ring

/-- 在同一运输多面体上，式 (1.1) 与式 (1.2) 有相同的最小点。 -/
theorem squaredGWLoss_isMinOn_iff {a : ι → ℝ} {b : κ → ℝ}
    (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (hx : cx.IsSymm) (hy : cy.IsSymm)
    {p : Plan ι κ} (hp : p ∈ transport a b) :
    IsMinOn (squaredGWLoss cx cy) (transport a b) p ↔
      IsMinOn (objective cx cy hx hy).value (transport a b) p := by
  constructor
  · intro h q hq
    have hle : squaredGWLoss cx cy p ≤ squaredGWLoss cx cy q := h hq
    rw [squaredGWLoss_eq_affine_objective cx cy hx hy hp,
      squaredGWLoss_eq_affine_objective cx cy hx hy hq] at hle
    change (objective cx cy hx hy).value p ≤ (objective cx cy hx hy).value q
    linarith only [hle]
  · intro h q hq
    change squaredGWLoss cx cy p ≤ squaredGWLoss cx cy q
    rw [squaredGWLoss_eq_affine_objective cx cy hx hy hp,
      squaredGWLoss_eq_affine_objective cx cy hx hy hq]
    have hle : (objective cx cy hx hy).value p ≤ (objective cx cy hx hy).value q := h hq
    linarith only [hle]

end GWIPG
