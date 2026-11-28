module

public import GWIPG.Projection
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace GWIPG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 式 (2.2) 的线性化目标与二次正则项。 -/
def projectionSubproblem (x g : E) (γ : ℝ) (p : E) : ℝ :=
  ⟪g, p - x⟫_ℝ + γ / 2 * ‖p - x‖ ^ 2

/-- 式 (2.2) 配方后得到梯度步中心和一个与候选点无关的常数。 -/
theorem projectionSubproblem_complete_square (x g p : E) {γ : ℝ} (hγ : 0 < γ) :
    projectionSubproblem x g γ p =
      γ * (‖p - (x - γ⁻¹ • g)‖ ^ 2 / 2) - ‖g‖ ^ 2 / (2 * γ) := by
  rw [projectionSubproblem, show p - (x - γ⁻¹ • g) = (p - x) + γ⁻¹ • g by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul_of_nonneg (inv_nonneg.mpr hγ.le),
    real_inner_comm g (p - x)]
  field_simp [hγ.ne']
  ring

/-- 正缩放和配方常数保留最小点，给出式 (2.2) 与式 (2.7) 的等价性。 -/
theorem projectionSubproblem_isMinOn_iff (x g : E) {γ : ℝ} (hγ : 0 < γ) (C : Set E) (p : E) :
    IsMinOn (projectionSubproblem x g γ) C p ↔
      IsMinOn (fun q => ‖q - (x - γ⁻¹ • g)‖ ^ 2 / 2) C p := by
  constructor
  · intro h q hq
    have hle : projectionSubproblem x g γ p ≤ projectionSubproblem x g γ q := h hq
    rw [projectionSubproblem_complete_square x g p hγ,
      projectionSubproblem_complete_square x g q hγ, sub_le_sub_iff_right] at hle
    exact (mul_le_mul_iff_right₀ hγ).1 hle
  · intro h q hq
    change projectionSubproblem x g γ p ≤ projectionSubproblem x g γ q
    rw [projectionSubproblem_complete_square x g p hγ,
      projectionSubproblem_complete_square x g q hγ, sub_le_sub_iff_right]
    exact (mul_le_mul_iff_right₀ hγ).2 (h hq)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

theorem Run.exactShadow_solves_projectionSubproblem (run : Run a b obj γ) (hγ : 0 < γ)
    (hne : (transport a b).Nonempty) (k : ℕ) :
    IsMinOn (projectionSubproblem (run.iterates k) (obj.grad (run.iterates k)) γ)
      (transport a b) (run.exactShadow hne k) :=
  (projectionSubproblem_isMinOn_iff (run.iterates k) (obj.grad (run.iterates k)) hγ _ _).2
    (run.exactShadow_spec hne k).minimizes

end GWIPG
