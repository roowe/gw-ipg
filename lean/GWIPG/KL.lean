module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set
open scoped Topology ENNReal

namespace GWIPG

/-- 附录 C 的函数类 Φν。 -/
structure KLProfile (ν : ℝ) (φ : ℝ → ℝ) : Prop where
  zero : φ 0 = 0
  nonneg : ∀ t ∈ Ico 0 ν, 0 ≤ φ t
  continuous_zero : ContinuousWithinAt φ (Ico 0 ν) 0
  concave : ConcaveOn ℝ (Ico 0 ν) φ
  contDiffOn : ContDiffOn ℝ 1 φ (Ioo 0 ν)
  deriv_pos : ∀ t ∈ Ioo 0 ν, 0 < deriv φ t

namespace KLProfile

variable {ν η : ℝ} {φ ψ : ℝ → ℝ}

theorem restrict (hφ : KLProfile η φ) (h : ν ≤ η) : KLProfile ν φ := by
  have hco : Ico (0 : ℝ) ν ⊆ Ico 0 η := fun _ ht => ⟨ht.1, ht.2.trans_le h⟩
  have hoo : Ioo (0 : ℝ) ν ⊆ Ioo 0 η := fun _ ht => ⟨ht.1, ht.2.trans_le h⟩
  exact ⟨hφ.zero, fun t ht => hφ.nonneg t (hco ht), hφ.continuous_zero.mono hco,
    hφ.concave.subset hco (convex_Ico _ _), hφ.contDiffOn.mono hoo,
    fun t ht => hφ.deriv_pos t (hoo ht)⟩

theorem differentiableAt (hφ : KLProfile ν φ) {t : ℝ} (ht : t ∈ Ioo 0 ν) :
    DifferentiableAt ℝ φ t :=
  (hφ.contDiffOn.differentiableOn (by decide) t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)

theorem add (hφ : KLProfile ν φ) (hψ : KLProfile ν ψ) :
    KLProfile ν (fun t => φ t + ψ t) := by
  refine ⟨by simp [hφ.zero, hψ.zero], fun t ht => add_nonneg (hφ.nonneg t ht) (hψ.nonneg t ht),
    hφ.continuous_zero.add hψ.continuous_zero, hφ.concave.add hψ.concave,
    hφ.contDiffOn.add hψ.contDiffOn, ?_⟩
  intro t ht
  rw [deriv_fun_add (hφ.differentiableAt ht) (hψ.differentiableAt ht)]
  exact add_pos (hφ.deriv_pos t ht) (hψ.deriv_pos t ht)

theorem identity (ν : ℝ) : KLProfile ν id :=
  ⟨rfl, fun _ ht => ht.1, continuousWithinAt_id, concaveOn_id (convex_Ico _ _),
    contDiff_id.contDiffOn, fun t _ => (hasDerivAt_id t).deriv.symm ▸ zero_lt_one⟩

/-- 有限个局部函数可取共同上界导数。加恒等函数也覆盖空指标集。 -/
theorem exists_deriv_ge {ι : Type*} (s : Finset ι) (profiles : ι → ℝ → ℝ)
    (hprofiles : ∀ i ∈ s, KLProfile ν (profiles i)) :
    ∃ φ, KLProfile ν φ ∧ ∀ t ∈ Ioo 0 ν, ∀ i ∈ s, deriv (profiles i) t ≤ deriv φ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, identity ν, by simp⟩
  | @insert i s hi ih =>
    have hpi := hprofiles i (Finset.mem_insert_self i s)
    obtain ⟨φ, hφ, hdom⟩ := ih (fun j hj => hprofiles j (Finset.mem_insert_of_mem hj))
    refine ⟨fun t => profiles i t + φ t, hpi.add hφ, ?_⟩
    intro t ht j hj
    rw [deriv_fun_add (hpi.differentiableAt ht) (hφ.differentiableAt ht)]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_add_of_nonneg_right (hφ.deriv_pos t ht).le
    · exact (hdom t ht j hj).trans (le_add_of_nonneg_left (hpi.deriv_pos t ht).le)

end KLProfile

/-- `slope` 允许取无穷大，以容纳空次微分的情形。 -/
def HasLocalKL {E : Type*} [TopologicalSpace E] (h : E → WithTop ℝ)
    (slope : E → ℝ≥0∞) (x : E) : Prop :=
  ∃ level : ℝ, h x = ↑level ∧ ∃ ν > 0, ∃ V ∈ 𝓝 x, ∃ φ, KLProfile ν φ ∧
    ∀ y ∈ V, ∀ value : ℝ, h y = ↑value → value - level ∈ Ioo 0 ν →
      1 ≤ ENNReal.ofReal (deriv φ (value - level)) * slope y

private theorem exists_pos_le_all {ι : Type*} (s : Finset ι) (ν : ι → ℝ)
    (hν : ∀ i ∈ s, 0 < ν i) : ∃ δ > 0, ∀ i ∈ s, δ ≤ ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
    refine ⟨min (ν i) δ, lt_min (hν i (Finset.mem_insert_self i s)) hδ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

/-- 命题 C.1 的紧性论证，适用于任意扩展非负的斜率函数。 -/
theorem uniformize_local_kl {E : Type*} [MetricSpace E] {h : E → WithTop ℝ}
    {slope : E → ℝ≥0∞} {Γ : Set E} {ζ : ℝ} (hΓ : IsCompact Γ)
    (hlevel : ∀ x ∈ Γ, h x = ↑ζ) (hlocal : ∀ x ∈ Γ, HasLocalKL h slope x) :
    ∃ μ > 0, ∃ ν > 0, ∃ φ, KLProfile ν φ ∧
      ∀ x : E, Metric.infEDist x Γ < ENNReal.ofReal μ →
        ∀ value : ℝ, h x = ↑value → value - ζ ∈ Ioo 0 ν →
          1 ≤ ENNReal.ofReal (deriv φ (value - ζ)) * slope x := by
  classical
  have hdata (i : Γ) : ∃ ν > 0, ∃ V, IsOpen V ∧ (i : E) ∈ V ∧ ∃ φ, KLProfile ν φ ∧
      ∀ y ∈ V, ∀ value : ℝ, h y = ↑value → value - ζ ∈ Ioo 0 ν →
        1 ≤ ENNReal.ofReal (deriv φ (value - ζ)) * slope y := by
    obtain ⟨level, hl, ν, hν, V, hV, φ, hφ, hbound⟩ := hlocal i i.property
    have hlζ : level = ζ := WithTop.coe_inj.mp (hl.symm.trans (hlevel i i.property))
    subst level
    exact ⟨ν, hν, interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV,
      φ, hφ, fun y hy => hbound y (interior_subset hy)⟩
  choose ν hν V hV hi φ hφ hbound using hdata
  have hcover : Γ ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hi ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hΓ.elim_finite_subcover V hV hcover
  have hopen : IsOpen (⋃ i ∈ s, V i) := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
  obtain ⟨μ, hμ, ht⟩ := hΓ.exists_thickening_subset_open hopen hs
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all s ν (fun i _ => hν i)
  obtain ⟨ψ, hψ, hdom⟩ := KLProfile.exists_deriv_ge s φ
    (fun i hi => (hφ i).restrict (hδle i hi))
  refine ⟨μ, hμ, δ, hδ, ψ, hψ, ?_⟩
  intro x hx value hv hd
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨his, hxV⟩ := mem_iUnion.mp hxi
  have hloc := hbound i x hxV value hv ⟨hd.1, hd.2.trans_le (hδle i his)⟩
  have hderiv := ENNReal.ofReal_le_ofReal (hdom (value - ζ) hd i his)
  exact hloc.trans (mul_le_mul' hderiv le_rfl)

end GWIPG
