module

public import GWIPG.Merit
public import GWIPG.PowerDescent
public import GWIPG.PowerKL
public import GWIPG.Quadratic

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace GWIPG

variable {α F : Type*} [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ α

private theorem locally_quadratic_power_gap (A : V →L[ℝ] F) (G : V →L[ℝ] V)
    (hG : G.toLinearMap.IsSymmetric) {r : F} {q : V} (hq : q ∈ nonnegativeFibre A r)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∃ C > 0, ∀ᶠ p in 𝓝 q, p ∈ nonnegativeFibre A r →
      |quadraticValue G p - quadraticValue G q| ^ θ ≤ C * ‖activeFaceGradient A G p‖ := by
  obtain ⟨K, hK, hbound⟩ := locally_quadratic_gap A G hG hq
  let gap (p : V) := |quadraticValue G p - quadraticValue G q|
  have hcont : Continuous gap := (((G.continuous.inner continuous_id).div_const 2).sub continuous_const).abs
  have hsmall := (hcont.tendsto q).eventually_le_const (show gap q < 1 by simp [gap])
  have hθ₀ : 0 ≤ θ := by linarith
  let C := max 1 (K ^ θ)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hbound, hsmall] with p hp hpSmall hfeas
  let g := ‖activeFaceGradient A G p‖
  change gap p ^ θ ≤ C * g
  have hg : 0 ≤ g := norm_nonneg _
  by_cases hgOne : g ≤ 1
  · have hgPow : (g ^ 2) ^ θ ≤ g := by
      rw [← Real.rpow_two, ← Real.rpow_mul hg]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hg hgOne zero_le_one (show 1 ≤ 2 * θ by linarith)
    calc
      _ ≤ (K * g ^ 2) ^ θ := Real.rpow_le_rpow (abs_nonneg _) (hp hfeas) hθ₀
      _ = K ^ θ * (g ^ 2) ^ θ := Real.mul_rpow hK.le (sq_nonneg _)
      _ ≤ K ^ θ * g := mul_le_mul_of_nonneg_left hgPow (Real.rpow_nonneg hK.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hg
  · calc
      _ ≤ (1 : ℝ) ^ θ := Real.rpow_le_rpow (abs_nonneg _) hpSmall hθ₀
      _ ≤ g := by simpa only [Real.one_rpow] using le_of_not_ge hgOne
      _ ≤ _ := le_mul_of_one_le_left hg (le_max_left _ _)

private theorem locally_scalar_power_gap {τ θ t₀ : ℝ} (hτ : 1 < τ) (ht₀ : 0 ≤ t₀)
    (hθ₀ : 0 ≤ θ) (hθ : (τ - 1) / τ ≤ θ) :
    ∃ C > 0, ∀ᶠ t in 𝓝 t₀, 0 ≤ t → |t ^ τ / τ - t₀ ^ τ / τ| ^ θ ≤ C * t ^ (τ - 1) := by
  have hτ₀ := zero_lt_one.trans hτ
  have hτsub := sub_pos.mpr hτ
  rcases ht₀.eq_or_lt with hz | htpos
  · subst t₀
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht ht₀
    rw [Real.zero_rpow hτ₀.ne', zero_div, sub_zero, one_mul,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht₀ _) hτ₀.le)]
    calc
      _ ≤ (t ^ τ) ^ θ := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg ht₀ _) hτ₀.le)
        (div_le_self (Real.rpow_nonneg ht₀ _) hτ.le) hθ₀
      _ = t ^ (τ * θ) := (Real.rpow_mul ht₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' ht₀ ht.le hτsub.le
        (by simpa only [mul_comm] using (div_le_iff₀ hτ₀).mp hθ)
  · let c := t₀ ^ (τ - 1) / 2
    have hc : 0 < c := half_pos (Real.rpow_pos_of_pos htpos _)
    have hcont : Continuous (fun t : ℝ => |t ^ τ / τ - t₀ ^ τ / τ|) :=
      ((Real.continuous_rpow_const hτ₀.le).div_const τ |>.sub continuous_const).abs
    have hsmall := (hcont.tendsto t₀).eventually_le_const (show
      |t₀ ^ τ / τ - t₀ ^ τ / τ| < 1 by simp)
    have hgrad := ((Real.continuous_rpow_const hτsub.le).tendsto t₀).eventually_const_lt
      (half_lt_self (Real.rpow_pos_of_pos htpos (τ - 1)))
    refine ⟨1 / c, one_div_pos.mpr hc, ?_⟩
    filter_upwards [hsmall, hgrad] with t ht hgrad _
    calc
      _ ≤ (1 : ℝ) ^ θ := Real.rpow_le_rpow (abs_nonneg _) ht hθ₀
      _ = c / c := by rw [Real.one_rpow, div_self hc.ne']
      _ ≤ t ^ (τ - 1) / c := div_le_div_of_nonneg_right hgrad.le hc.le
      _ = _ := by ring

/-- 式 (C.1) 在其有限值域内满足 KL 性质，允许任意实数 τ > 1。 -/
theorem meritFunction_kl {A : V →L[ℝ] F} {r : F} {G : V →L[ℝ] V}
    (hG : G.toLinearMap.IsSymmetric) {τ : ℝ} (hτ : 1 < τ) {x : MeritSpace α}
    (hx : x ∈ meritDomain A r) : KurdykaLojasiewiczAt (meritFunction A r G τ) x := by
  let θ := max (1 / 2) ((τ - 1) / τ)
  have hθ : 1 / 2 ≤ θ := le_max_left _ _
  have hθτ : (τ - 1) / τ ≤ θ := le_max_right _ _
  have hθ₀ : 0 ≤ θ := by linarith
  have hθ₁ : θ < 1 := max_lt (by norm_num) ((div_lt_iff₀ (zero_lt_one.trans hτ)).mpr (by linarith))
  have ⟨hp, ht⟩ := mem_meritDomain.mp hx
  obtain ⟨C, hC, hc⟩ := locally_quadratic_power_gap A G hG hp hθ
  obtain ⟨D, hD, hd⟩ := locally_scalar_power_gap hτ ht hθ₀ hθτ
  refine ⟨⟨meritGradient G τ x, (mem_limitingSubdifferential_merit hG hτ).mpr
    ⟨hx, by simp⟩⟩, ?_⟩
  have hfinite : meritFunction A r G τ x = ↑(meritSmooth G τ x) := extendedOn_of_mem hx
  refine hasLocalKL_of_subgradient_power_bound hfinite
    (K := (2 : ℝ) ^ θ * (C + D)) (by positivity) hθ₀ hθ₁ ?_
  have hcloseP := ((WithLp.fstL 2 ℝ V ℝ).continuous.tendsto x).eventually hc
  have hcloseT := ((WithLp.sndL 2 ℝ V ℝ).continuous.tendsto x).eventually hd
  filter_upwards [hcloseP, hcloseT] with y hyP hyT value hvalue hgt d hsub
  obtain ⟨hy, rfl⟩ := extendedOn_eq_coe_iff.mp hvalue
  obtain ⟨hyPfeas, hyTfeas⟩ := mem_meritDomain.mp hy
  obtain ⟨hnormP, hnormT⟩ := merit_subgradient_norm_bounds hG hτ hsub
  let v := quadraticValue G y.fst - quadraticValue G x.fst
  let w := y.snd ^ τ / τ - x.snd ^ τ / τ
  have heq : meritSmooth G τ y - meritSmooth G τ x = v + w := by unfold meritSmooth v w; ring
  have hpos : 0 < v + w := by rwa [← heq, sub_pos]
  have hP : |v| ^ θ ≤ C * ‖d‖ :=
    (hyP hyPfeas).trans (mul_le_mul_of_nonneg_left hnormP hC.le)
  have hT : |w| ^ θ ≤ D * ‖d‖ :=
    (hyT hyTfeas).trans (mul_le_mul_of_nonneg_left hnormT hD.le)
  rw [heq]
  calc
    _ ≤ (|v| + |w|) ^ θ := Real.rpow_le_rpow hpos.le
      (by simpa [abs_of_pos hpos] using abs_add_le v w) hθ₀
    _ ≤ (2 : ℝ) ^ θ * (|v| ^ θ + |w| ^ θ) := rpow_add_le (abs_nonneg _) (abs_nonneg _) hθ₀
    _ ≤ (2 : ℝ) ^ θ * (C * ‖d‖ + D * ‖d‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hP hT) (by positivity)
    _ = _ := by ring

section GW

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (a : ι → ℝ) (b : κ → ℝ) (cx : Matrix ι ι ℝ) (cy : Matrix κ κ ℝ)

/-- 式 (1.2) 对应的式 (C.1)。 -/
def gwMeritFunction (τ : ℝ) (x : MeritSpace (ι × κ)) : WithTop ℝ :=
  meritFunction marginalMap (packMarginals a b) ((-2 : ℝ) • gwOperator cx cy) τ x

theorem gwMeritFunction_eq_coe_iff (hx : cx.IsSymm) (hy : cy.IsSymm) (τ : ℝ)
    (x : MeritSpace (ι × κ)) (v : ℝ) :
    gwMeritFunction a b cx cy τ x = ↑v ↔ x.fst ∈ transport a b ∧ 0 ≤ x.snd ∧
      (objective cx cy hx hy).value x.fst + x.snd ^ τ / τ = v := by
  have hq : quadraticValue ((-2 : ℝ) • gwOperator cx cy) x.fst =
      (objective cx cy hx hy).value x.fst := by
    change ⟪(-2 : ℝ) • gwOperator cx cy x.fst, x.fst⟫_ℝ / 2 = -⟪gwOperator cx cy x.fst, x.fst⟫_ℝ
    rw [real_inner_smul_left]
    ring
  rw [gwMeritFunction, meritFunction, extendedOn_eq_coe_iff, mem_meritDomain, ← transport_eq_fibre]
  simp only [meritSmooth, hq, and_assoc]

theorem gwMeritFunction_kl (hx : cx.IsSymm) (hy : cy.IsSymm) {τ : ℝ} (hτ : 1 < τ)
    {x : MeritSpace (ι × κ)} (hp : x.fst ∈ transport a b) (ht : 0 ≤ x.snd) :
    KurdykaLojasiewiczAt (gwMeritFunction a b cx cy τ) x := by
  let A : Plan ι κ →L[ℝ] Marginals ι κ := marginalMap
  let G : Plan ι κ →L[ℝ] Plan ι κ := (-2 : ℝ) • gwOperator cx cy
  have hG : G.toLinearMap.IsSymmetric := (gwOperator_symmetric hx hy).smul (c := (-2 : ℝ)) rfl
  have hfeas : x.fst ∈ nonnegativeFibre A (packMarginals a b) :=
    (transport_eq_fibre a b) ▸ hp
  change KurdykaLojasiewiczAt (meritFunction A (packMarginals a b) G τ) x
  exact meritFunction_kl (A := A) (G := G) (x := x) hG hτ
    (mem_meritDomain.mpr ⟨hfeas, ht⟩)

theorem gw_stationary_iff_zero_mem_limitingSubdifferential (hx : cx.IsSymm) (hy : cy.IsSymm)
    (p : Plan ι κ) : Stationary a b (objective cx cy hx hy) p ↔
      0 ∈ limitingSubdifferential (extendedOn (transport a b) (objective cx cy hx hy).value) p := by
  let obj := objective cx cy hx hy
  change Stationary a b obj p ↔ 0 ∈ limitingSubdifferential (extendedOn (transport a b) obj.value) p
  have hC : Convex ℝ (transport a b) := by
    rw [transport_eq_fibre]
    exact nonnegativeFibre_convex _ _
  have hcalc := mem_limitingSubdifferential_extendedOn (x := p) (d := 0)
    (f := obj.value) (g := obj.grad) hC (objective_hasGradientAt cx cy hx hy) obj.continuous_grad
  exact (by simpa only [Stationary, zero_sub, inner_neg_left, neg_nonpos] using hcalc.symm)

end GW

end GWIPG
