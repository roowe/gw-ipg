module

public import GWIPG.Variational
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace GWIPG

variable {E : Type*}

/-- 约束集上的目标值，约束集外取正无穷。 -/
noncomputable def extendedOn (C : Set E) (f : E → ℝ) (x : E) : WithTop ℝ := by
  classical
  exact if x ∈ C then ↑(f x) else ⊤

theorem extendedOn_of_mem {C : Set E} {f : E → ℝ} {x : E} (hx : x ∈ C) :
    extendedOn C f x = ↑(f x) := by
  classical
  simp [extendedOn, hx]

theorem extendedOn_eq_coe_iff {C : Set E} {f : E → ℝ} {x : E} {v : ℝ} :
    extendedOn C f x = ↑v ↔ x ∈ C ∧ f x = v := by
  classical
  by_cases hx : x ∈ C <;> simp [extendedOn, hx]

theorem extendedOn_lowerSemicontinuous [TopologicalSpace E] {C : Set E} {f : E → ℝ}
    (hC : IsClosed C) (hf : Continuous f) : LowerSemicontinuous (extendedOn C f) := by
  classical
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  induction b using WithTop.recTopCoe with
  | top => simpa only [Iic_top, preimage_univ] using (isClosed_univ : IsClosed (univ : Set E))
  | coe b =>
    have heq : extendedOn C f ⁻¹' Iic (↑b : WithTop ℝ) = C ∩ f ⁻¹' Iic b := by
      ext x
      by_cases hx : x ∈ C <;> simp [extendedOn, hx]
    rw [heq]
    exact hC.inter (isClosed_Iic.preimage hf)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem normal_of_eventual_bound {C : Set E} {x d : E} (hC : Convex ℝ C) (hx : x ∈ C)
    (hnear : ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ C → ⟪d, y - x⟫_ℝ ≤ ε * ‖y - x‖) :
    ∀ y ∈ C, ⟪d, y - x⟫_ℝ ≤ 0 := by
  intro y hy
  let w := y - x
  let ray (t : ℝ) := x + t • w
  have hray : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 x) := by simpa [ray] using hray.tendsto 0
  have hbound (ε : ℝ) (hε : 0 < ε) : ⟪d, w⟫_ℝ ≤ ε * ‖w‖ := by
    have hlocal := (htend.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (hnear ε hε)
    have hinterval : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
        with t ht₀ ht₁
      exact ⟨ht₀, ht₁⟩
    obtain ⟨t, ht, htest⟩ := (hinterval.and hlocal).exists
    have h := htest (hC.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩)
    simp only [ray, add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1] at h
    exact le_of_mul_le_mul_left (by simpa only [mul_left_comm ε t] using h) ht.1
  apply le_of_forall_pos_le_add
  intro ε hε
  have hdpos : 0 < ‖w‖ + 1 := by positivity
  have h := hbound (ε / (‖w‖ + 1)) (div_pos hε hdpos)
  calc
    ⟪d, y - x⟫_ℝ ≤ ε / (‖w‖ + 1) * ‖w‖ := h
    _ ≤ 0 + ε := by
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hdpos]
      linarith

variable [CompleteSpace E]

private theorem real_gradient_remainder {f : E → ℝ} {x g : E} (hf : HasGradientAt f g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x - ⟪g, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
  simpa only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using
    hf.hasFDerivAt.isLittleO.bound hε

theorem mem_frechetSubdifferential_extendedOn {C : Set E} {f : E → ℝ} {x d g : E}
    (hC : Convex ℝ C) (hf : HasGradientAt f g x) :
    d ∈ frechetSubdifferential (extendedOn C f) x ↔
      x ∈ C ∧ ∀ y ∈ C, ⟪d - g, y - x⟫_ℝ ≤ 0 := by
  constructor
  · rintro ⟨level, hlevel, h⟩
    obtain ⟨hx, rfl⟩ := extendedOn_eq_coe_iff.mp hlevel
    refine ⟨hx, normal_of_eventual_bound hC hx ?_⟩
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    filter_upwards [h _ hhalf, real_gradient_remainder hf hhalf] with y htest hcalc
    intro hy
    have hfval := htest (f y) (extendedOn_of_mem hy)
    have hupper := (abs_le.mp hcalc).2
    rw [inner_sub_left]
    linarith only [hfval, hupper]
  · rintro ⟨hx, hnormal⟩
    refine ⟨f x, extendedOn_of_mem hx, ?_⟩
    intro ε hε
    filter_upwards [real_gradient_remainder hf hε] with y hcalc
    intro value hvalue
    obtain ⟨hy, rfl⟩ := extendedOn_eq_coe_iff.mp hvalue
    have hlower := (abs_le.mp hcalc).1
    have hinner := hnormal y hy
    rw [inner_sub_left] at hinner
    linarith only [hlower, hinner]

/-- 光滑函数加凸集指示函数的极限次微分。 -/
theorem mem_limitingSubdifferential_extendedOn {C : Set E} {f : E → ℝ} {g : E → E} {x d : E}
    (hC : Convex ℝ C) (hf : ∀ y, HasGradientAt f (g y) y) (hg : Continuous g) :
    d ∈ limitingSubdifferential (extendedOn C f) x ↔
      x ∈ C ∧ ∀ y ∈ C, ⟪d - g x, y - x⟫_ℝ ≤ 0 := by
  constructor
  · rintro ⟨level, hx, points, gradients, values, hp, hd, _, hfr⟩
    refine ⟨(extendedOn_eq_coe_iff.mp hx).1, fun y hy => ?_⟩
    have ht : Tendsto (fun k => ⟪gradients k - g (points k), y - points k⟫_ℝ)
        atTop (𝓝 ⟪d - g x, y - x⟫_ℝ) :=
      (hd.sub ((hg.tendsto x).comp hp)).inner (tendsto_const_nhds.sub hp)
    exact le_of_tendsto ht (Eventually.of_forall fun k =>
      (mem_frechetSubdifferential_extendedOn hC (hf (points k))).mp (hfr k).2 |>.2 y hy)
  · intro hd
    exact frechetSubdifferential_subset_limiting _ _
      ((mem_frechetSubdifferential_extendedOn hC (hf x)).mpr hd)

end GWIPG
