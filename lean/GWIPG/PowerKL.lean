module

public import GWIPG.Variational
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace GWIPG

private def powerProfile (K θ t : ℝ) : ℝ := K / (1 - θ) * t ^ (1 - θ)

private theorem powerProfile_hasDerivAt {K θ t : ℝ} (hθ : θ < 1) (ht : 0 < t) :
    HasDerivAt (powerProfile K θ) (K * t ^ (-θ)) t := by
  have hq : 0 < 1 - θ := sub_pos.mpr hθ
  have h := (Real.hasDerivAt_rpow_const (p := 1 - θ) (.inl ht.ne')).const_mul (K / (1 - θ))
  have heq : K / (1 - θ) * ((1 - θ) * t ^ (1 - θ - 1)) = K * t ^ (-θ) := by
    rw [show 1 - θ - 1 = -θ by ring, ← mul_assoc, div_mul_cancel₀ _ hq.ne']
  change HasDerivAt (fun y : ℝ => K / (1 - θ) * y ^ (1 - θ)) _ t
  simpa only [heq] using h

private theorem powerProfile_spec {K θ : ℝ} (hK : 0 < K) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (ν : ℝ) : KLProfile ν (powerProfile K θ) := by
  have hq : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hunit : 1 - θ ≤ 1 := sub_le_self _ hθ₀
  have hc : 0 < K / (1 - θ) := div_pos hK hq
  have hsub : Ico (0 : ℝ) ν ⊆ Ici 0 := fun _ ht => ht.1
  refine ⟨by simp [powerProfile, Real.zero_rpow hq.ne'], fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hc.le (Real.rpow_nonneg ht.1 _)
  · exact ((Real.continuous_rpow_const hq.le).const_mul _).continuousWithinAt
  · exact ((Real.concaveOn_rpow hq.le hunit).smul hc.le).subset hsub (convex_Ico _ _)
  · intro t ht
    have hpow := Real.contDiffAt_rpow_const_of_ne (p := 1 - θ) (n := 1) ht.1.ne'
    exact ((contDiffAt_const.mul hpow) : ContDiffAt ℝ 1 (powerProfile K θ) t).contDiffWithinAt
  · intro t ht
    rw [(powerProfile_hasDerivAt hθ₁ ht.1).deriv]
    exact mul_pos hK (Real.rpow_pos_of_pos ht.1 _)

/-- 局部幂次斜率界给出定义 C.1 所需的凹函数。 -/
theorem hasLocalKL_of_subgradient_power_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → WithTop ℝ} {x : E} {level K θ : ℝ}
    (hx : h x = ↑level) (hK : 0 < K) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hbound : ∀ᶠ y in 𝓝 x, ∀ value : ℝ, h y = ↑value → level < value →
      ∀ d ∈ limitingSubdifferential h y, (value - level) ^ θ ≤ K * ‖d‖) :
    HasLocalKL h (fun y => Metric.infEDist 0 (limitingSubdifferential h y)) x := by
  let U := {y | ∀ value : ℝ, h y = ↑value → level < value →
    ∀ d ∈ limitingSubdifferential h y, (value - level) ^ θ ≤ K * ‖d‖}
  refine ⟨level, hx, 1, zero_lt_one, U, hbound, powerProfile K θ, powerProfile_spec hK hθ₀ hθ₁ 1, ?_⟩
  intro y hy value hv hd
  let s := value - level
  have hs : 0 < s := hd.1
  have hd₀ : 0 ≤ K * s ^ (-θ) := mul_nonneg hK.le (Real.rpow_nonneg hs.le _)
  have hinf : ENNReal.ofReal (s ^ θ / K) ≤ Metric.infEDist 0 (limitingSubdifferential h y) := by
    apply Metric.le_infEDist.mpr
    intro d hdmem
    rw [edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK).mpr
      (by simpa only [mul_comm] using hy value hv (sub_pos.mp hs) d hdmem))
  have hone : (K * s ^ (-θ)) * (s ^ θ / K) = 1 := by
    rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, mul_one,
      div_self hK.ne']
  rw [(powerProfile_hasDerivAt hθ₁ hs).deriv, ← ENNReal.ofReal_one, ← hone, ENNReal.ofReal_mul hd₀]
  exact mul_le_mul' le_rfl hinf

end GWIPG
