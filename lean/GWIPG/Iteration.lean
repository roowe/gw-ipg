module

public import GWIPG.Transport
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 附录 A 用到的目标函数估计。后续由平方损失 GW 的二次型给出这些数据。 -/
structure Objective (ι κ : Type*) [Fintype ι] [Fintype κ] where
  value : Plan ι κ → ℝ
  grad : Plan ι κ → Plan ι κ
  L : ℝ
  L_nonneg : 0 ≤ L
  continuous_value : Continuous value
  continuous_grad : Continuous grad
  grad_bound : ∀ p, ‖grad p‖ ≤ L * ‖p‖
  taylor_bound : ∀ p q, |value q - value p - ⟪grad p, q - p⟫_ℝ| ≤ L / 2 * ‖q - p‖ ^ 2

def positivePart (p : Plan ι κ) : Plan ι κ := WithLp.toLp 2 fun ij => max (p ij) 0

omit [Fintype ι] [Fintype κ] in
@[simp] theorem positivePart_apply (p : Plan ι κ) (ij : ι × κ) :
    positivePart p ij = max (p ij) 0 := rfl

omit [Fintype ι] [Fintype κ] in
theorem positivePart_nonnegative (p : Plan ι κ) : Nonnegative (positivePart p) :=
  fun ij => le_max_right (p ij) 0

theorem positivePart_inequality (z q : Plan ι κ) (hq : Nonnegative q) :
    ⟪positivePart z - z, positivePart z - q⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_nonpos
  intro ij _
  rw [Real.inner_apply]
  change (max (z ij) 0 - z ij) * (max (z ij) 0 - q ij) ≤ 0
  by_cases hz : 0 ≤ z ij
  · simp [max_eq_left hz]
  · rw [max_eq_right (le_of_not_ge hz)]
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (le_of_not_ge hz)) (sub_nonpos.mpr (hq ij))

theorem positivePart_minimizes (z q : Plan ι κ) (hq : Nonnegative q) :
    ‖z - positivePart z‖ ≤ ‖z - q‖ := by
  let p := positivePart z
  change ‖z - p‖ ≤ ‖z - q‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [show z - q = (z - p) + (p - q) by abel, norm_add_sq_real]
  have hcross : 0 ≤ ⟪z - p, p - q⟫_ℝ := by
    rw [← neg_sub p z, inner_neg_left]
    exact neg_nonneg.mpr (positivePart_inequality z q hq)
  linarith [sq_nonneg ‖p - q‖]

/-- Algorithm 1 的无限迭代。逐轮关系对应式 (2.1) 和 (2.3)。 -/
structure Run (a : ι → ℝ) (b : κ → ℝ) (obj : Objective ι κ) (γ : ℝ) where
  iterates : ℕ → Plan ι κ
  dual : ℕ → Marginals ι κ
  tolerance : ℕ → ℝ
  initial_nonnegative : Nonnegative (iterates 0)
  tolerance_nonnegative : ∀ k, 0 ≤ tolerance k
  step : ∀ k, iterates (k + 1) = positivePart
    (marginalMap.adjoint (dual (k + 1)) + iterates k - γ⁻¹ • obj.grad (iterates k))
  residual_le : ∀ k, ‖marginalMap (iterates (k + 1)) - packMarginals a b‖ ≤
    tolerance k / (1 + ‖dual (k + 1)‖)

variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

def Run.initializedTolerance (run : Run a b obj γ) : ℕ → ℝ
  | 0 => ‖marginalMap (run.iterates 0) - packMarginals a b‖
  | k + 1 => run.tolerance k

def Run.totalTolerance (run : Run a b obj γ) : ℝ := ∑' k, run.initializedTolerance k

def Run.descentError (run : Run a b obj γ) (k : ℕ) : ℝ :=
  4 * γ * (Fintype.card ι + Fintype.card κ) *
    (run.initializedTolerance k ^ 2 + run.tolerance k ^ 2) +
  (6 * run.totalTolerance + 4) * 2 * γ * (Fintype.card ι + Fintype.card κ) * run.tolerance k

theorem Run.iterates_nonnegative (run : Run a b obj γ) (k : ℕ) : Nonnegative (run.iterates k) := by
  cases k with
  | zero => exact run.initial_nonnegative
  | succ k => rw [run.step k]; exact positivePart_nonnegative _

theorem Run.initializedTolerance_nonneg (run : Run a b obj γ) (k : ℕ) :
    0 ≤ run.initializedTolerance k := by
  cases k with
  | zero => exact norm_nonneg _
  | succ k => exact run.tolerance_nonnegative k

theorem Run.summable_initializedTolerance (run : Run a b obj γ)
    (hε : Summable run.tolerance) : Summable run.initializedTolerance :=
  (summable_nat_add_iff 1).1 hε

theorem Run.residual_le_initializedTolerance (run : Run a b obj γ) (k : ℕ) :
    ‖marginalMap (run.iterates k) - packMarginals a b‖ ≤ run.initializedTolerance k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    refine (run.residual_le k).trans ?_
    exact div_le_self (run.tolerance_nonnegative k) (le_add_of_nonneg_right (norm_nonneg _))

/-- 备注 2.1 的归一化界。 -/
theorem Run.dual_residual_inner_le (run : Run a b obj γ) (k : ℕ) :
    |⟪run.dual (k + 1), marginalMap (run.iterates (k + 1)) - packMarginals a b⟫_ℝ| ≤
      run.tolerance k := by
  let y := run.dual (k + 1)
  let residual := marginalMap (run.iterates (k + 1)) - packMarginals a b
  have h := (le_div_iff₀ (by positivity : 0 < 1 + ‖y‖)).mp (run.residual_le k)
  calc
    _ ≤ ‖y‖ * ‖residual‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖residual‖ * (1 + ‖y‖) := by
      rw [mul_comm ‖y‖]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ ≤ _ := h

theorem Run.marginalResidual_tendsto_zero (run : Run a b obj γ)
    (hε : Tendsto run.tolerance atTop (𝓝 0)) :
    Tendsto (fun k => ‖marginalMap (run.iterates (k + 1)) - packMarginals a b‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun k => run.residual_le_initializedTolerance (k + 1)) hε

private theorem dimension_one_le {a : ι → ℝ} (ha : ∑ i, a i = 1) (κ : Type*) [Fintype κ] :
    (1 : ℝ) ≤ (Fintype.card ι : ℝ) + Fintype.card κ := by
  have hnonempty : Nonempty ι := by
    by_contra! hempty
    let _ : IsEmpty ι := hempty
    simp at ha
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 hnonempty
  exact_mod_cast (show 1 ≤ Fintype.card ι + Fintype.card κ by omega)

theorem Run.approximate_normal (run : Run a b obj γ) (hγ : obj.L < γ)
    (ha : ∑ i, a i = 1) (hE : 0 ≤ run.totalTolerance) (k : ℕ)
    {p q : Plan ι κ} (hp : p ∈ transport a b) (hq : q ∈ transport a b)
    (hclose : ‖run.iterates (k + 1) - p‖ ≤
      2 * Real.sqrt (Fintype.card ι + Fintype.card κ) *
        ‖marginalMap (run.iterates (k + 1)) - packMarginals a b‖)
    (hbefore : ‖run.iterates k‖ ≤ 1 + 2 * Real.sqrt (Fintype.card ι + Fintype.card κ) *
      run.totalTolerance)
    (hafter : ‖run.iterates (k + 1)‖ ≤ 1 + 2 * Real.sqrt (Fintype.card ι + Fintype.card κ) *
      run.totalTolerance) :
    ⟪-(obj.grad (run.iterates k) + γ • (run.iterates (k + 1) - run.iterates k)), q - p⟫_ℝ ≤
      (6 * run.totalTolerance + 4) * 2 * γ * (Fintype.card ι + Fintype.card κ) * run.tolerance k := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let x := run.iterates k
  let next := run.iterates (k + 1)
  let y := run.dual (k + 1)
  let z := A.adjoint y + x - γ⁻¹ • obj.grad x
  let normal := next - z
  let v := obj.grad x + γ • (next - x)
  let residual := A next - packMarginals a b
  let d : ℝ := Fintype.card ι + Fintype.card κ
  let B := 1 + 2 * Real.sqrt d * run.totalTolerance
  let C := (6 * run.totalTolerance + 4) * 2 * γ * d
  have hpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  have hB : 0 ≤ B := (norm_nonneg x).trans hbefore
  have hd : 1 ≤ d := dimension_one_le ha κ
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hstep : next = positivePart z := run.step k
  have hn : ⟪normal, next - q⟫_ℝ ≤ 0 := by
    change ⟪next - z, next - q⟫_ℝ ≤ 0
    rw [hstep]
    exact positivePart_inequality z q hq.1
  have hv : v = γ • normal + γ • A.adjoint y := by
    simp only [v, normal, z, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    abel
  have hAp : A p = packMarginals a b := (mem_transport_iff.mp hp).2
  have hAq : A q = packMarginals a b := (mem_transport_iff.mp hq).2
  have hzero : ⟪A.adjoint y, q - p⟫_ℝ = 0 := by
    rw [A.adjoint_inner_left, map_sub, hAp, hAq, sub_self, inner_zero_right]
  have hres_inner : ⟪A.adjoint y, p - next⟫_ℝ = -(inner ℝ y residual) := by
    rw [A.adjoint_inner_left, map_sub, hAp, ← inner_neg_right]
    congr 1
    exact (neg_sub _ _).symm
  have hsplit : ⟪-v, q - p⟫_ℝ =
      γ * ⟪normal, p - next⟫_ℝ + γ * ⟪normal, next - q⟫_ℝ := by
    rw [hv, inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hzero]
    simp only [inner_sub_right]
    ring
  have hv_inner : ⟪v, p - next⟫_ℝ =
      γ * ⟪normal, p - next⟫_ℝ - γ * ⟪y, residual⟫_ℝ := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, hres_inner]
    ring
  have hv_norm : ‖v‖ ≤ 3 * γ * B := calc
    ‖v‖ ≤ ‖obj.grad x‖ + ‖γ • (next - x)‖ := norm_add_le _ _
    _ ≤ obj.L * B + γ * (B + B) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      exact add_le_add ((obj.grad_bound x).trans (mul_le_mul_of_nonneg_left hbefore obj.L_nonneg))
        (mul_le_mul_of_nonneg_left ((norm_sub_le next x).trans (add_le_add hafter hbefore)) hpos.le)
    _ ≤ 3 * γ * B := by nlinarith [mul_le_mul_of_nonneg_right hγ.le hB]
  have hroot : Real.sqrt d ≤ d :=
    (Real.sqrt_le_left hd0).2 (by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)])
  have hfac : 3 * γ * B * (2 * Real.sqrt d) ≤ C := calc
    _ = 6 * γ * Real.sqrt d + 12 * γ * run.totalTolerance * d := by
      calc
        _ = 6 * γ * Real.sqrt d + 12 * γ * run.totalTolerance * Real.sqrt d ^ 2 := by
          dsimp [B]
          ring
        _ = _ := by rw [Real.sq_sqrt hd0]
    _ ≤ C := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_left hroot hpos.le, mul_nonneg hpos.le hd0]
  have hγC : γ ≤ C := calc
    γ ≤ γ * d := le_mul_of_one_le_right hpos.le hd
    _ ≤ C := by
      dsimp [C]
      have hfactor : 1 ≤ (6 * run.totalTolerance + 4) * 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hfactor (mul_nonneg hpos.le hd0)]
  have hbudget : ‖residual‖ * (1 + ‖y‖) ≤ run.tolerance k :=
    (le_div_iff₀ (by positivity : 0 < 1 + ‖y‖)).1 (run.residual_le k)
  change ⟪-v, q - p⟫_ℝ ≤ C * run.tolerance k
  calc
    ⟪-v, q - p⟫_ℝ ≤ ⟪v, p - next⟫_ℝ + γ * ⟪y, residual⟫_ℝ := by
      linarith [hsplit, hv_inner, mul_nonpos_of_nonneg_of_nonpos hpos.le hn]
    _ ≤ ‖v‖ * ‖p - next‖ + γ * (‖y‖ * ‖residual‖) :=
      add_le_add (real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hpos.le)
    _ ≤ C * ‖residual‖ + C * (‖y‖ * ‖residual‖) := by
      have hp_norm : ‖p - next‖ ≤ 2 * Real.sqrt d * ‖residual‖ := by
        rw [norm_sub_rev]
        exact hclose
      apply add_le_add
      · calc
          _ ≤ (3 * γ * B) * (2 * Real.sqrt d * ‖residual‖) :=
            mul_le_mul hv_norm hp_norm (norm_nonneg _) (by positivity)
          _ = (3 * γ * B * (2 * Real.sqrt d)) * ‖residual‖ := by ring
          _ ≤ C * ‖residual‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right hγC (by positivity)
    _ = C * (‖residual‖ * (1 + ‖y‖)) := by ring
    _ ≤ C * run.tolerance k := mul_le_mul_of_nonneg_left hbudget (hpos.le.trans hγC)

private theorem four_point (x next p p' : Plan ι κ) :
    ⟪next - x, p - p'⟫_ℝ =
      (‖p - x‖ ^ 2 - ‖p - next‖ ^ 2 - ‖p' - x‖ ^ 2 + ‖p' - next‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left, inner_sub_right, real_inner_comm]
  ring

/-- 论文 v2 式 (2.6)，其中 k=0 的前一轮误差取初始边际残差。 -/
theorem Run.shadow_descent (run : Run a b obj γ) (hγ : obj.L < γ) (k : ℕ)
    {p p' : Plan ι κ}
    (hclose : ‖p - run.iterates k‖ ≤
      2 * Real.sqrt (Fintype.card ι + Fintype.card κ) * run.initializedTolerance k)
    (hclose' : ‖p' - run.iterates (k + 1)‖ ≤
      2 * Real.sqrt (Fintype.card ι + Fintype.card κ) * run.tolerance k)
    (hn : ⟪-(obj.grad (run.iterates k) + γ • (run.iterates (k + 1) - run.iterates k)), p - p'⟫_ℝ ≤
      (6 * run.totalTolerance + 4) * 2 * γ * (Fintype.card ι + Fintype.card κ) * run.tolerance k) :
    obj.value p' - obj.value p ≤
      -(γ - obj.L) / 2 * ‖p' - run.iterates k‖ ^ 2 -
        γ / 2 * ‖p - run.iterates (k + 1)‖ ^ 2 + run.descentError k := by
  let x := run.iterates k
  let next := run.iterates (k + 1)
  let d : ℝ := Fintype.card ι + Fintype.card κ
  let e := run.initializedTolerance k
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  have upper := (abs_le.mp (obj.taylor_bound x p')).2
  have lower := (abs_le.mp (obj.taylor_bound x p)).1
  have hinner : ⟪obj.grad x, p' - x⟫_ℝ - ⟪obj.grad x, p - x⟫_ℝ =
      -⟪obj.grad x, p - p'⟫_ℝ := by
    simp only [inner_sub_right]
    ring
  change ⟪-(obj.grad x + γ • (next - x)), p - p'⟫_ℝ ≤ _ at hn
  rw [inner_neg_left, inner_add_left, real_inner_smul_left, four_point] at hn
  have hsq (s t : Plan ι κ) {err : ℝ} (he : 0 ≤ err)
      (hs : ‖s - t‖ ≤ 2 * Real.sqrt d * err) : ‖s - t‖ ^ 2 ≤ 4 * d * err ^ 2 := calc
    _ ≤ (2 * Real.sqrt d * err) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hs
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd]
      ring
  have hsq_before := hsq p x (run.initializedTolerance_nonneg k) hclose
  have hsq_after := hsq p' next (run.tolerance_nonnegative k) hclose'
  have hγL := mul_le_mul_of_nonneg_right hγ.le (sq_nonneg ‖p - x‖)
  have herr_before := mul_le_mul_of_nonneg_left hsq_before hpos.le
  have herr_after := mul_le_mul_of_nonneg_left hsq_after hpos.le
  have hnonneg : 0 ≤ γ * ‖p' - next‖ ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
  change obj.value p' - obj.value p ≤
      -(γ - obj.L) / 2 * ‖p' - x‖ ^ 2 - γ / 2 * ‖p - next‖ ^ 2 +
        (4 * γ * d * (e ^ 2 + run.tolerance k ^ 2) +
          (6 * run.totalTolerance + 4) * 2 * γ * d * run.tolerance k)
  nlinarith only [upper, lower, hn, hinner, hγL, herr_before, herr_after, hnonneg]

end GWIPG
