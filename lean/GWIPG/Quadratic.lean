module

public import GWIPG.Convergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- 矩阵在 EuclideanSpace 上诱导的算子范数，即论文的谱范数。 -/
def spectralNorm {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

def coefficientMatrix (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) :
    Matrix (ι × κ) (ι × κ) ℝ :=
  fun ij st => cx ij.1 st.1 * cy ij.2 st.2

/-- 平方损失 GW 目标的线性部分。对称成本下，作用为 Π ↦ Cₓ Π Cᵧ。 -/
def gwOperator (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) : Plan ι κ →L[ℝ] Plan ι κ :=
  (coefficientMatrix cx cy).toEuclideanLin.toContinuousLinearMap

theorem gwOperator_apply (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (p : Plan ι κ) (i : ι) (j : κ) :
    gwOperator cx cy p (i, j) = ∑ s, cx i s * ∑ t, cy j t * p (s, t) := by
  change (∑ st : ι × κ, cx i st.1 * cy j st.2 * p st) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

theorem gwOperator_eq_matrix_mul {cx : Matrix ι ι ℝ} {cy : Matrix κ κ ℝ} (hy : cy.IsSymm)
    (p : Plan ι κ) (i : ι) (j : κ) :
    gwOperator cx cy p (i, j) = (cx * Matrix.of (fun s t => p (s, t)) * cy) i j := by
  rw [gwOperator_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (cx i s * ·) ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [Matrix.of_apply, hy.apply j t, mul_comm]

theorem gwOperator_symmetric {cx : Matrix ι ι ℝ} {cy : Matrix κ κ ℝ}
    (hx : cx.IsSymm) (hy : cy.IsSymm) :
    (gwOperator cx cy).toLinearMap.IsSymmetric := by
  change (coefficientMatrix cx cy).toEuclideanLin.IsSymmetric
  rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_iff_isSymm]
  ext ij st
  change cx st.1 ij.1 * cy st.2 ij.2 = cx ij.1 st.1 * cy ij.2 st.2
  rw [hx.apply, hy.apply]

private def column (p : Plan ι κ) (j : κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => p (i, j)

private def transposePlan (p : Plan ι κ) : Plan κ ι :=
  WithLp.toLp 2 fun ij => p (ij.2, ij.1)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_sq_columns (p : Plan ι κ) :
    ‖p‖ ^ 2 = ∑ j, ‖column p j‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_transposePlan (p : Plan ι κ) : ‖transposePlan p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ j, ∑ i, p (i, j) ^ 2) = ∑ i, ∑ j, p (i, j) ^ 2
  exact Finset.sum_comm

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_le_of_column_bounds {p q : Plan ι κ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖column p j‖ ≤ c * ‖column q j‖) : ‖p‖ ≤ c * ‖q‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, norm_sq_columns p, norm_sq_columns q, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).2 (h j)

theorem gwOperator_norm_bound (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (p : Plan ι κ) :
    ‖gwOperator cx cy p‖ ≤ spectralNorm cx * spectralNorm cy * ‖p‖ := by
  let right : Plan ι κ := WithLp.toLp 2 fun (i, j) => ∑ t, cy j t * p (i, t)
  have hr : ‖right‖ ≤ spectralNorm cy * ‖p‖ := by
    rw [← norm_transposePlan right, ← norm_transposePlan p]
    apply norm_le_of_column_bounds (norm_nonneg _)
    intro i
    exact cy.toEuclideanLin.toContinuousLinearMap.le_opNorm (column (transposePlan p) i)
  have hl : ‖gwOperator cx cy p‖ ≤ spectralNorm cx * ‖right‖ := by
    apply norm_le_of_column_bounds (norm_nonneg _)
    intro j
    have hcol : column (gwOperator cx cy p) j = cx.toEuclideanLin (column right j) := by
      ext i
      exact gwOperator_apply cx cy p i j
    rw [hcol]
    exact cx.toEuclideanLin.toContinuousLinearMap.le_opNorm (column right j)
  exact hl.trans ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- 式 (1.2) 的二次目标，L = 2 ‖Cₓ‖₂ ‖Cᵧ‖₂。 -/
def objective (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ) (hx : cx.IsSymm) (hy : cy.IsSymm) :
    Objective ι κ where
  value p := -⟪gwOperator cx cy p, p⟫_ℝ
  grad p := (-2 : ℝ) • gwOperator cx cy p
  L := 2 * spectralNorm cx * spectralNorm cy
  L_nonneg := by unfold spectralNorm; positivity
  continuous_value := ((gwOperator cx cy).continuous.inner continuous_id).neg
  continuous_grad := (gwOperator cx cy).continuous.const_smul (-2 : ℝ)
  grad_bound p := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (gwOperator_norm_bound cx cy p) (by norm_num)).trans_eq
      (by ring)
  taylor_bound p q := by
    let T := gwOperator cx cy
    have hsym : ⟪T q, p⟫_ℝ = ⟪T p, q⟫_ℝ :=
      (gwOperator_symmetric hx hy q p).trans (real_inner_comm (T p) q)
    change |(-⟪T q, q⟫_ℝ) - (-⟪T p, p⟫_ℝ) - ⟪(-2 : ℝ) • T p, q - p⟫_ℝ| ≤ _
    have hid : (-⟪T q, q⟫_ℝ) - (-⟪T p, p⟫_ℝ) - ⟪(-2 : ℝ) • T p, q - p⟫_ℝ =
        -⟪T (q - p), q - p⟫_ℝ := by
      simp only [map_sub, real_inner_smul_left, inner_sub_left, inner_sub_right, hsym]
      ring
    rw [hid, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (gwOperator_norm_bound cx cy (q - p)) (norm_nonneg _)).trans_eq
        (by ring))

theorem objective_hasGradientAt (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ)
    (hx : cx.IsSymm) (hy : cy.IsSymm) (p : Plan ι κ) :
    HasGradientAt (objective cx cy hx hy).value ((objective cx cy hx hy).grad p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T := gwOperator cx cy
  change HasFDerivAt (fun q => -(inner ℝ (T q) q))
    (InnerProductSpace.toDual ℝ (Plan ι κ) ((-2 : ℝ) • T p)) p
  have hderiv : HasFDerivAt (fun q => -(inner ℝ (T q) q)) _ p :=
    (T.hasFDerivAt.inner ℝ (hasFDerivAt_id p)).neg
  refine hderiv.congr_fderiv ?_
  ext q
  change -(⟪T p, q⟫_ℝ + ⟪T q, p⟫_ℝ) = ⟪(-2 : ℝ) • T p, q⟫_ℝ
  have hsym : ⟪T q, p⟫_ℝ = ⟪T p, q⟫_ℝ :=
    (gwOperator_symmetric hx hy q p).trans (real_inner_comm (T p) q)
  rw [hsym, real_inner_smul_left]
  ring

theorem objective_grad_norm_sub_le (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ)
    (hx : cx.IsSymm) (hy : cy.IsSymm) (p q : Plan ι κ) :
    ‖(objective cx cy hx hy).grad p - (objective cx cy hx hy).grad q‖ ≤
      (objective cx cy hx hy).L * ‖p - q‖ := by
  let T := gwOperator cx cy
  change ‖(-2 : ℝ) • T p - (-2 : ℝ) • T q‖ ≤ _
  rw [← smul_sub, ← map_sub]
  exact (objective cx cy hx hy).grad_bound (p - q)

/-- 平方损失 GW-iPG 的定理 2.1。 -/
theorem gw_theorem_2_1 {a : ι → ℝ} {b : κ → ℝ} {γ : ℝ}
    {cx : Matrix ι ι ℝ} {cy : Matrix κ κ ℝ} {hx : cx.IsSymm} {hy : cy.IsSymm}
    (run : Run a b (objective cx cy hx hy) γ)
    (hγ : 2 * spectralNorm cx * spectralNorm cy < γ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haMass : ∑ i, a i = 1) (hbMass : ∑ j, b j = 1)
    (hε : Summable run.tolerance) :
    ∃ shadow valueLimit, Theorem21 run shadow valueLimit :=
  theorem_2_1 run hγ ha hb haMass hbMass hε

end GWIPG
