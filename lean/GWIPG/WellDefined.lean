module

public import GWIPG.ProjectionDual

@[expose] public section

noncomputable section

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ}

/-- 式 (2.4) 对任意非负容差可达，精确投影的对偶向量也覆盖零容差。 -/
theorem algorithm1_next_exists (hne : (transport a b).Nonempty) (obj : Objective ι κ)
    (γ : ℝ) (x : Plan ι κ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ y : Marginals ι κ,
      let next := positivePart (marginalMap.adjoint y + x - γ⁻¹ • obj.grad x)
      next ∈ transport a b ∧
        ‖marginalMap next - packMarginals a b‖ ≤ ε / (1 + ‖y‖) := by
  let z := x - γ⁻¹ • obj.grad x
  obtain ⟨y, hy⟩ := exactProjection_eq_positivePart hne z
  have hnext : positivePart (marginalMap.adjoint y + x - γ⁻¹ • obj.grad x) ∈ transport a b := by
    rw [add_sub_assoc]
    change positivePart (marginalMap.adjoint y + z) ∈ transport a b
    rw [hy]
    exact (exactProjection_spec hne z).1
  refine ⟨y, hnext, ?_⟩
  rw [(mem_transport_iff.mp hnext).2, sub_self, norm_zero]
  exact div_nonneg hε (by positivity)

/-- §2 的良定义性。对给定初值和非负容差，存在满足 Algorithm 1 的无限延拓。 -/
theorem algorithm1_well_defined (hne : (transport a b).Nonempty) (obj : Objective ι κ) (γ : ℝ)
    (initial : Plan ι κ) (hinit : Nonnegative initial)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    ∃ run : Run a b obj γ, run.iterates 0 = initial ∧ run.tolerance = ε ∧
      ∀ k, run.iterates (k + 1) ∈ transport a b := by
  have hnext (k : ℕ) (x : Plan ι κ) := algorithm1_next_exists hne obj γ x (hε k)
  choose select hselect using hnext
  let x : ℕ → Plan ι κ := Nat.rec initial fun k p =>
    positivePart (marginalMap.adjoint (select k p) + p - γ⁻¹ • obj.grad p)
  let y : ℕ → Marginals ι κ
    | 0 => 0
    | k + 1 => select k (x k)
  let run : Run a b obj γ :=
    { iterates := x
      dual := y
      tolerance := ε
      initial_nonnegative := hinit
      tolerance_nonnegative := hε
      step := fun _ => rfl
      residual_le := fun k => (hselect k (x k)).2 }
  exact ⟨run, rfl, rfl, fun k => (hselect k (x k)).1⟩

end GWIPG
