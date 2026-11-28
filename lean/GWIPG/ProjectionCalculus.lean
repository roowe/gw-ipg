module

public import GWIPG.ProjectionDual
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

private def halfPositiveSquare (t : ℝ) : ℝ := (max t 0) ^ 2 / 2

private theorem halfPositiveSquare_hasDerivAt_nonzero (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt halfPositiveSquare (max t 0) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hloc : halfPositiveSquare =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      simp [halfPositiveSquare, max_eq_right (Set.mem_Iio.mp hu).le]
    rw [max_eq_right hneg.le]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq hloc
  · have hloc : halfPositiveSquare =ᶠ[𝓝 t] fun u : ℝ => u ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu
      simp [halfPositiveSquare, max_eq_left (Set.mem_Ioi.mp hu).le]
    have hcalc : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have hderiv : (2 : ℝ) * t ^ ((2 : ℕ) - 1) / 2 = t := by
        norm_num
      simpa only [Nat.cast_ofNat, hderiv] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    rw [max_eq_left hpos.le]
    exact hcalc.congr_of_eventuallyEq hloc

private theorem halfPositiveSquare_hasDerivAt (t : ℝ) :
    HasDerivAt halfPositiveSquare (max t 0) t := by
  by_cases ht : t = 0
  · subst t
    have hmax : Continuous (fun u : ℝ => max u 0) := continuous_id.max continuous_const
    have hcont : Continuous halfPositiveSquare := (hmax.pow 2).div_const 2
    have h := hasDerivAt_of_hasDerivAt_of_ne halfPositiveSquare_hasDerivAt_nonzero
      (x := (0 : ℝ)) hcont.continuousAt (hmax.continuousAt (x := 0))
    simpa only [max_self] using h
  · exact halfPositiveSquare_hasDerivAt_nonzero t ht

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (a : ι → ℝ) (b : κ → ℝ) (z : Plan ι κ)

omit [Fintype ι] [Fintype κ] in
theorem positivePart_continuous : Continuous (positivePart : Plan ι κ → Plan ι κ) :=
  (PiLp.continuous_toLp 2 (fun _ : ι × κ => ℝ)).comp
    (continuous_pi fun ij => (PiLp.continuous_apply 2 (fun _ : ι × κ => ℝ) ij).max continuous_const)

/-- 式 (2.5) 的梯度是行、列边际残差的拼接。 -/
def projectionDualGradient (y : Marginals ι κ) : Marginals ι κ :=
  marginalMap (positivePart (marginalMap.adjoint y + z)) - packMarginals a b

theorem projectionDual_hasGradientAt (y : Marginals ι κ) :
    HasGradientAt (projectionDualValue a b z) (projectionDualGradient a b z y) y := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let r := packMarginals a b
  let p := positivePart (A.adjoint y + z)
  let coordinate (ij : ι × κ) : Marginals ι κ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) ij).comp A.adjoint
  have hcomponent (ij : ι × κ) :
      HasFDerivAt (fun u : Marginals ι κ => halfPositiveSquare ((A.adjoint u + z) ij))
        (p ij • coordinate ij) y := by
    have hlin : HasFDerivAt (fun u : Marginals ι κ => (A.adjoint u + z) ij) (coordinate ij) y :=
      (coordinate ij).hasFDerivAt.add_const (z ij)
    exact (halfPositiveSquare_hasDerivAt ((A.adjoint y + z) ij)).comp_hasFDerivAt y hlin
  let dual := InnerProductSpace.toDual ℝ (Marginals ι κ)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun ij _ => hcomponent ij
  have hfull := hsum.sub ((dual r).hasFDerivAt (x := y))
  have hformula : projectionDualValue a b z =
      fun u => (∑ ij, halfPositiveSquare ((A.adjoint u + z) ij)) - dual r u := by
    funext u
    change ‖positivePart (A.adjoint u + z)‖ ^ 2 / 2 - ⟪r, u⟫_ℝ = _
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, hformula]
  refine hfull.congr_fderiv ?_
  ext u
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul]
  change (∑ ij, p ij * (A.adjoint u) ij) - ⟪r, u⟫_ℝ = ⟪A p - r, u⟫_ℝ
  rw [inner_sub_left, ← A.adjoint_inner_right]
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem projectionDualGradient_continuous : Continuous (projectionDualGradient a b z) := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  have harg : Continuous (fun y => A.adjoint y + z) :=
    A.adjoint.continuous.add (continuous_const : Continuous (fun _ : Marginals ι κ => z))
  exact (A.continuous.comp (positivePart_continuous.comp harg)).sub continuous_const

theorem projectionDual_contDiff : ContDiff ℝ 1 (projectionDualValue a b z) := by
  let dual := InnerProductSpace.toDual ℝ (Marginals ι κ)
  have hf (y : Marginals ι κ) := (projectionDual_hasGradientAt a b z y).hasFDerivAt
  refine contDiff_one_iff_fderiv.2 ⟨fun y => (hf y).differentiableAt, ?_⟩
  have heq : fderiv ℝ (projectionDualValue a b z) = dual ∘ projectionDualGradient a b z :=
    funext fun y => (hf y).fderiv
  rw [heq]
  exact dual.continuous.comp (projectionDualGradient_continuous a b z)

theorem projectionDual_support (y u : Marginals ι κ) :
    projectionDualValue a b z y + ⟪projectionDualGradient a b z y, u - y⟫_ℝ ≤
      projectionDualValue a b z u := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let r := packMarginals a b
  let p := positivePart (A.adjoint y + z)
  have hinner (v : Marginals ι κ) :
      ⟪p, A.adjoint v + z⟫_ℝ = ⟪A p, v⟫_ℝ + ⟪p, z⟫_ℝ := by
    rw [inner_add_right, A.adjoint_inner_right]
  have hp := inner_positivePart_eq_sq (A.adjoint y + z)
  change ⟪p, A.adjoint y + z⟫_ℝ = ‖p‖ ^ 2 at hp
  rw [hinner] at hp
  have hu := positivePart_sq_support (A.adjoint u + z) p (positivePart_nonnegative _)
  rw [hinner] at hu
  change ‖p‖ ^ 2 / 2 - ⟪r, y⟫_ℝ + ⟪A p - r, u - y⟫_ℝ ≤
    ‖positivePart (A.adjoint u + z)‖ ^ 2 / 2 - ⟪r, u⟫_ℝ
  simp only [inner_sub_left, inner_sub_right]
  linarith only [hp, hu]

theorem projectionDual_convex : ConvexOn ℝ Set.univ (projectionDualValue a b z) := by
  let f := projectionDualValue a b z
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hsum
  let w := s • x + t • y
  let g := projectionDualGradient a b z w
  have hx := mul_le_mul_of_nonneg_left (projectionDual_support a b z w x) hs
  have hy := mul_le_mul_of_nonneg_left (projectionDual_support a b z w y) ht
  have hzero : s * ⟪g, x - w⟫_ℝ + t * ⟪g, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have heq : s • (x - w) + t • (y - w) = 0 := by
      calc
        _ = (s • x + t • y) - (s • w + t • w) := by simp only [smul_sub]; abel
        _ = _ := by rw [← add_smul, hsum, one_smul]; exact sub_self w
    rw [heq, inner_zero_right]
  change f w ≤ s * f x + t * f y
  nlinarith only [hx, hy, hzero, congrArg (fun u : ℝ => u * f w) hsum]

theorem projectionDual_minimizer_iff (y : Marginals ι κ) :
    IsMinOn (projectionDualValue a b z) Set.univ y ↔ projectionDualGradient a b z y = 0 := by
  constructor
  · intro h
    let dual := InnerProductSpace.toDual ℝ (Marginals ι κ)
    have hz := (h.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (projectionDual_hasGradientAt a b z y).hasFDerivAt
    apply dual.injective
    rw [map_zero]
    exact hz
  · intro h u _
    have hh := projectionDual_support a b z y u
    change projectionDualValue a b z y ≤ projectionDualValue a b z u
    simpa only [h, inner_zero_left, add_zero] using hh

theorem projectionDual_minimizer_recovers_projection (hne : (transport a b).Nonempty)
    {y : Marginals ι κ} (hy : IsMinOn (projectionDualValue a b z) Set.univ y) :
    positivePart (marginalMap.adjoint y + z) = exactProjection hne z := by
  have hz := (projectionDual_minimizer_iff a b z y).1 hy
  have hr : marginalMap (positivePart (marginalMap.adjoint y + z)) = packMarginals a b :=
    sub_eq_zero.mp hz
  have hproj := positivePart_projection_on_fibre z y
  change ProjectionOn (nonnegativeFibre marginalMap
    (marginalMap (positivePart (marginalMap.adjoint y + z)))) z
    (positivePart (marginalMap.adjoint y + z)) at hproj
  rw [hr, ← transport_eq_fibre a b] at hproj
  exact hproj.unique (exactProjection_spec hne z)

/-- 收敛到对偶最小点的内层序列最终满足任意正容差的式 (2.4)。 -/
theorem projectionDual_eventually_accepts {u : ℕ → Marginals ι κ} {y : Marginals ι κ}
    (hu : Tendsto u atTop (𝓝 y))
    (hy : IsMinOn (projectionDualValue a b z) Set.univ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖projectionDualGradient a b z (u n)‖ ≤ ε / (1 + ‖u n‖) := by
  let f (v : Marginals ι κ) := ‖projectionDualGradient a b z v‖ * (1 + ‖v‖)
  have hcont : Continuous f :=
    (projectionDualGradient_continuous a b z).norm.mul (continuous_const.add continuous_norm)
  have hlim : Tendsto (fun n => f (u n)) atTop (𝓝 0) := by
    have hy0 := (projectionDual_minimizer_iff a b z y).1 hy
    simpa only [f, Function.comp_def, hy0, norm_zero, zero_mul] using
      (hcont.tendsto y).comp hu
  filter_upwards [hlim.eventually_le_const hε] with n hn
  exact (le_div_iff₀ (by positivity)).2 hn

end GWIPG
