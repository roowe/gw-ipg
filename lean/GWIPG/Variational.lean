module

public import GWIPG.KL
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace GWIPG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 附录 C 的 Fréchet 次微分，用 `liminf` 条件的逐个 ε 形式表示。 -/
def frechetSubdifferential (h : E → WithTop ℝ) (x : E) : Set E :=
  {d | ∃ level : ℝ, h x = ↑level ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    ∀ value : ℝ, h y = ↑value → level + ⟪d, y - x⟫_ℝ - ε * ‖y - x‖ ≤ value}

/-- 附录 C 的极限次微分，序列同时收敛于点、函数值和次梯度。 -/
def limitingSubdifferential (h : E → WithTop ℝ) (x : E) : Set E :=
  {d | ∃ level : ℝ, h x = ↑level ∧ ∃ (p g : ℕ → E) (values : ℕ → ℝ),
    Tendsto p atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 d) ∧ Tendsto values atTop (𝓝 level) ∧
    ∀ k, h (p k) = ↑(values k) ∧ g k ∈ frechetSubdifferential h (p k)}

theorem frechetSubdifferential_subset_limiting (h : E → WithTop ℝ) (x : E) :
    frechetSubdifferential h x ⊆ limitingSubdifferential h x := by
  intro d hd
  have hd' := hd
  obtain ⟨level, hx, _⟩ := hd'
  exact ⟨level, hx, fun _ => x, fun _ => d, fun _ => level,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => ⟨hx, hd⟩⟩

/-- 定义 C.1。正的有限半径足够，因为局部区间可缩小。 -/
def KurdykaLojasiewiczAt (h : E → WithTop ℝ) (x : E) : Prop :=
  (limitingSubdifferential h x).Nonempty ∧
    HasLocalKL h (fun y => Metric.infEDist 0 (limitingSubdifferential h y)) x

/-- 命题 C.1。常值紧集上的局部 KL 不等式可用同一函数及同一组半径。 -/
theorem proposition_C_1 {h : E → WithTop ℝ} {Γ : Set E} {ζ : ℝ} (hΓ : IsCompact Γ)
    (hlevel : ∀ x ∈ Γ, h x = ↑ζ) (hlocal : ∀ x ∈ Γ, KurdykaLojasiewiczAt h x) :
    ∃ μ > 0, ∃ ν > 0, ∃ φ, KLProfile ν φ ∧
      ∀ x : E, Metric.infEDist x Γ < ENNReal.ofReal μ → ↑ζ < h x → h x < ↑(ζ + ν) →
        ∃ value : ℝ, h x = ↑value ∧
          1 ≤ ENNReal.ofReal (deriv φ (value - ζ)) * Metric.infEDist 0 (limitingSubdifferential h x) := by
  obtain ⟨μ, hμ, ν, hν, φ, hφ, huniform⟩ :=
    uniformize_local_kl hΓ hlevel fun x hx => (hlocal x hx).2
  refine ⟨μ, hμ, ν, hν, φ, hφ, ?_⟩
  intro x hx hlo hhi
  obtain ⟨value, hv⟩ := WithTop.ne_top_iff_exists.mp hhi.ne_top
  have hv := hv.symm
  rw [hv, WithTop.coe_lt_coe] at hlo hhi
  exact ⟨value, hv, huniform x hx value hv ⟨sub_pos.mpr hlo, (sub_lt_iff_lt_add').mpr hhi⟩⟩

end GWIPG
