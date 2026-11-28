module

public import GWIPG.ExactDescent
public import GWIPG.PowerDescent
public import GWIPG.Quadratic
public import GWIPG.QuadraticGap

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace GWIPG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {a : ι → ℝ} {b : κ → ℝ} {obj : Objective ι κ} {γ : ℝ}

private theorem Run.exactShadow_active_grad_bound (run : Run a b obj γ) (hγ : 0 < γ)
    (hne : (transport a b).Nonempty)
    (hLip : ∀ p q, ‖obj.grad p - obj.grad q‖ ≤ obj.L * ‖p - q‖) (k : ℕ) :
    ‖activeFaceGradient marginalMap obj.grad (run.exactShadow hne k)‖ ≤
      (obj.L + γ) * ‖run.exactShadow hne k - run.iterates k‖ := by
  let p := run.exactShadow hne k
  let x := run.iterates k
  let V := faceDirections marginalMap (positiveSupport p)
  have hp := run.exactShadow_spec hne k
  rw [transport_eq_fibre a b] at hp
  have hcenter : V.starProjection (run.projectionCenter k - p) = 0 :=
    hp.projected_normal_eq_zero
  have hnormal : V.starProjection (obj.grad x + γ • (p - x)) = 0 := by
    have h := congrArg V.starProjection (run.projectionCenter_scaled hγ hne k)
    change V.starProjection (γ • (run.projectionCenter k - p)) =
      V.starProjection (-(obj.grad x + γ • (p - x))) at h
    rw [map_smul, hcenter, smul_zero, map_neg] at h
    exact neg_eq_zero.mp h.symm
  let w := obj.grad p - (obj.grad x + γ • (p - x))
  have hw : V.starProjection w = V.starProjection (obj.grad p) := by
    rw [show w = obj.grad p - (obj.grad x + γ • (p - x)) from rfl, map_sub, hnormal, sub_zero]
  change ‖V.starProjection (obj.grad p)‖ ≤ (obj.L + γ) * ‖p - x‖
  calc
    _ = ‖V.starProjection w‖ := congrArg norm hw.symm
    _ ≤ ‖w‖ := V.norm_starProjection_apply_le w
    _ ≤ ‖obj.grad p - obj.grad x‖ + γ * ‖p - x‖ := by
      rw [show w = (obj.grad p - obj.grad x) - γ • (p - x) by dsimp [w]; abel,
        ← norm_smul_of_nonneg hγ.le]
      exact norm_sub_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add (hLip p x) le_rfl

private theorem exactShadow_finite_length (run : Run a b obj γ) (hγ : obj.L < γ)
    {hne : (transport a b).Nonempty} {ω valueLimit : ℝ} (hω : 0 < ω)
    (haMass : ∑ i, a i = 1) (hε : Summable run.tolerance)
    (herror : ∀ k, ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤ ω * run.tolerance k)
    (analysis : ExactShadowAnalysis run hne ω valueLimit)
    (G : Plan ι κ →L[ℝ] Plan ι κ) (hG : G.toLinearMap.IsSymmetric)
    (hval : obj.value = quadraticValue G) (hgrad : obj.grad = ⇑G)
    {τ : ℝ} (hτ : 1 < τ)
    (hTail : Summable (fun k => squareTail run.tolerance k ^ (1 - 1 / τ))) :
    Summable (fun k => ‖run.exactShadow hne (k + 1) - run.exactShadow hne k‖) := by
  let P := run.exactShadow hne
  let tail := squareTail run.tolerance
  let r := 1 - 1 / τ
  let θ := max (1 / 2 : ℝ) r
  let c := (γ - obj.L) / 2
  let β := γ * ω ^ 2
  let energy (k : ℕ) := run.exactEnergy hne ω k - valueLimit
  let step (k : ℕ) := ‖P (k + 1) - P k‖
  let gradSize (k : ℕ) := ‖activeFaceGradient marginalMap G (P k)‖
  let err (k : ℕ) := run.tolerance k + tail (k + 1) ^ r
  let L := obj.L + γ
  have hγpos : 0 < γ := obj.L_nonneg.trans_lt hγ
  have hc : 0 < c := by dsimp [c]; linarith
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (div_lt_self zero_lt_one hτ).le
  have hr₁ : r < 1 := by
    have hdiv : 0 < 1 / τ := one_div_pos.mpr (zero_lt_one.trans hτ)
    dsimp [r]
    linarith
  have hθhalf : (1 / 2 : ℝ) ≤ θ := le_max_left _ _
  have hθ₀ : 0 ≤ θ := by linarith
  have hθ₁ : θ < 1 := max_lt (by norm_num) hr₁
  have hrθ : r ≤ θ := le_max_right _ _
  have hβ : 0 ≤ β := mul_nonneg hγpos.le (sq_nonneg ω)
  have hL : 0 ≤ L := add_nonneg obj.L_nonneg hγpos.le
  have htail₀ (k : ℕ) : 0 ≤ tail k := squareTail_nonneg _ _
  have henergy₀ (k : ℕ) : 0 ≤ energy k := sub_nonneg.mpr (analysis.energy_lower k)
  have hstep₀ (k : ℕ) : 0 ≤ step k := norm_nonneg _
  have herr₀ (k : ℕ) : 0 ≤ err k :=
    add_nonneg (run.tolerance_nonnegative k) (Real.rpow_nonneg (htail₀ _) _)
  have herrSum : Summable err := hε.add ((summable_nat_add_iff 1).2 hTail)
  have hLip (p q : Plan ι κ) : ‖obj.grad p - obj.grad q‖ ≤ obj.L * ‖p - q‖ := by
    simpa only [hgrad, map_sub] using obj.grad_bound (p - q)
  have hgradBound (k : ℕ) : gradSize k ≤ L * ‖P k - run.iterates k‖ := by
    have h := run.exactShadow_active_grad_bound hγpos hne hLip k
    rw [hgrad] at h
    exact h
  have hgradT : Tendsto gradSize atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hgradBound ?_
    simpa only [mul_zero] using analysis.same_index_gap_tendsto.const_mul L
  have hmem (k : ℕ) : P k ∈ nonnegativeFibre marginalMap (packMarginals a b) :=
    mem_transport_iff.mp (run.exactShadow_spec hne k).1
  have hcompact : IsCompact (nonnegativeFibre marginalMap (packMarginals a b)) := by
    rw [← transport_eq_fibre a b]
    exact transport_compact b haMass
  have hvalueT : Tendsto (fun k => quadraticValue G (P k)) atTop (𝓝 valueLimit) := by
    rw [← hval]
    exact analysis.cost_tendsto
  obtain ⟨K, hK, hgap⟩ := eventually_quadratic_gap
    (marginalMap (ι := ι) (κ := κ)) G hG (r := packMarginals a b)
    (x := P) (l := valueLimit) hcompact hmem hvalueT hgradT
  let B := max K β
  let scale := B ^ θ * (2 : ℝ) ^ θ
  let rel := 1 + L + L * ω
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  have hscale : 0 < scale := mul_pos (Real.rpow_pos_of_pos hB _) (by positivity)
  have hLω : 0 ≤ L * ω := mul_nonneg hL hω.le
  have hrel₁ : 1 ≤ rel := by dsimp [rel]; linarith only [hL, hLω]
  have hrelStep : L ≤ rel := by dsimp [rel]; linarith only [hLω]
  have hrelErr : L * ω ≤ rel := by dsimp [rel]; linarith only [hL]
  have hdesc (k : ℕ) : c * step k ^ 2 ≤ energy k - energy (k + 1) := calc
    _ ≤ c * (step k ^ 2 + ‖P (k + 1) - run.iterates (k + 1)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hc.le
    _ ≤ _ := (analysis.energy_descent k).trans_eq (by dsimp only [energy]; ring)
  apply summable_steps_of_power_descent hc hθ₀ hθ₁
    (M := scale * rel) (mul_pos hscale (zero_lt_one.trans_le hrel₁))
    hstep₀ henergy₀ herr₀ herrSum hdesc
  have hsuc : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hgradSmall := hgradT.eventually_le_const zero_lt_one
  have htailSmall := (squareTail_tendsto_zero run.tolerance).eventually_le_const zero_lt_one
  filter_upwards [hsuc.eventually hgap, hsuc.eventually hgradSmall, hsuc.eventually htailSmall]
    with k hgapk hgk htk
  have hk : obj.value (P (k + 1)) - valueLimit ≤ K * gradSize (k + 1) ^ 2 := by
    rw [hval]
    exact (le_abs_self _).trans hgapk
  have hmerit : energy (k + 1) ≤ B * (gradSize (k + 1) ^ 2 + tail (k + 1)) := calc
    _ = (obj.value (P (k + 1)) - valueLimit) + β * tail (k + 1) := by
      dsimp only [energy, Run.exactEnergy, P, β, tail]
      ring
    _ ≤ K * gradSize (k + 1) ^ 2 + β * tail (k + 1) := add_le_add hk le_rfl
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (htail₀ _))
  have hdist : ‖P (k + 1) - run.iterates (k + 1)‖ ≤ step k + ω * run.tolerance k := calc
    _ = ‖(P (k + 1) - P k) + (P k - run.iterates (k + 1))‖ := congrArg norm (by abel)
    _ ≤ step k + ‖P k - run.iterates (k + 1)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_sub_rev]; exact add_le_add le_rfl (herror k)
  have hrelBound : gradSize (k + 1) + tail (k + 1) ^ r ≤ rel * (step k + err k) := calc
    _ ≤ L * (step k + ω * run.tolerance k) + tail (k + 1) ^ r :=
      add_le_add ((hgradBound (k + 1)).trans (mul_le_mul_of_nonneg_left hdist hL)) le_rfl
    _ = L * step k + (L * ω) * run.tolerance k + 1 * tail (k + 1) ^ r := by ring
    _ ≤ rel * step k + rel * run.tolerance k + rel * tail (k + 1) ^ r :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hrelStep (hstep₀ k))
        (mul_le_mul_of_nonneg_right hrelErr (run.tolerance_nonnegative k)))
        (mul_le_mul_of_nonneg_right hrel₁ (Real.rpow_nonneg (htail₀ _) _))
    _ = _ := by dsimp only [err]; ring
  have hpower := energy_rpow_le (henergy₀ (k + 1)) (norm_nonneg _) hgk
    (htail₀ (k + 1)) htk hB.le hθhalf hr₀ hrθ hmerit
  exact hpower.trans ((mul_le_mul_of_nonneg_left hrelBound hscale.le).trans_eq (by ring))

/-- 定理 2.2 的三项结论及其证明中的有限长度结论。 -/
structure Theorem22 (run : Run a b obj γ) (hne : (transport a b).Nonempty)
    (ω valueLimit : ℝ) (limit : Plan ι κ) : Prop where
  projection_error : ∀ k, ‖run.iterates (k + 1) - run.exactShadow hne k‖ ≤ ω * run.tolerance k
  sufficient_descent : ∀ k, (γ - obj.L) / 2 *
      (‖run.exactShadow hne (k + 1) - run.exactShadow hne k‖ ^ 2 +
        ‖run.exactShadow hne (k + 1) - run.iterates (k + 1)‖ ^ 2) ≤
      obj.value (run.exactShadow hne k) - obj.value (run.exactShadow hne (k + 1)) +
        γ * ω ^ 2 * run.tolerance k ^ 2
  shadow_analysis : ExactShadowAnalysis run hne ω valueLimit
  shadow_finite_length : Summable (fun k => ‖run.exactShadow hne (k + 1) - run.exactShadow hne k‖)
  shadow_tendsto : Tendsto (run.exactShadow hne) atTop (𝓝 limit)
  iterates_tendsto : Tendsto run.iterates atTop (𝓝 limit)
  limit_stationary : Stationary a b obj limit
  limit_value : obj.value limit = valueLimit

theorem theorem_2_2_quadratic (run : Run a b obj γ) (hγ : obj.L < γ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haMass : ∑ i, a i = 1) (hbMass : ∑ j, b j = 1)
    (hε : Summable run.tolerance)
    (G : Plan ι κ →L[ℝ] Plan ι κ) (hG : G.toLinearMap.IsSymmetric)
    (hval : obj.value = quadraticValue G) (hgrad : obj.grad = ⇑G)
    {τ : ℝ} (hτ : 1 < τ)
    (hTail : Summable (fun k => squareTail run.tolerance k ^ (1 - 1 / τ))) :
    ∃ (hne : (transport a b).Nonempty) (ω valueLimit : ℝ) (p : Plan ι κ),
      0 < ω ∧ Theorem22 run hne ω valueLimit p := by
  have hne := transport_nonempty ha hb (haMass.trans hbMass.symm)
  obtain ⟨ω, hω, hbound⟩ := proposition_2_1 run hne
  have herror k := (hbound k).2
  obtain ⟨valueLimit, analysis⟩ := run.exactShadow_analysis hγ ha hb haMass hbMass hε hne hω herror
  have hlength := exactShadow_finite_length run hγ hω haMass hε herror analysis G hG hval hgrad hτ hTail
  have hcauchy : CauchySeq (run.exactShadow hne) := cauchySeq_of_summable_dist (by
    simpa only [dist_eq_norm, norm_sub_rev] using hlength)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hgap : Tendsto (fun k => ‖run.iterates k - run.exactShadow hne k‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using analysis.same_index_gap_tendsto
  have hconv := tendsto_of_norm_sub_tendsto_zero hp hgap
  have hpoint : AccumulationPoint (run.exactShadow hne) p := ⟨id, strictMono_id, hp⟩
  have hstat := analysis.accumulation_stationary p hpoint
  exact ⟨hne, ω, valueLimit, p, hω,
    ⟨herror, run.exactShadow_descent hγ hne hω herror, analysis, hlength, hp, hconv, hstat.1, hstat.2⟩⟩

/-- 论文 v2 的定理 2.2。平方损失下，式 (2.8) 的 τ 可取任意大于 1 的实数。 -/
theorem gw_theorem_2_2 [DecidableEq ι] [DecidableEq κ]
    {cx : Matrix ι ι ℝ} {cy : Matrix κ κ ℝ} {hx : cx.IsSymm} {hy : cy.IsSymm}
    (run : Run a b (objective cx cy hx hy) γ)
    (hγ : 2 * spectralNorm cx * spectralNorm cy < γ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (haMass : ∑ i, a i = 1) (hbMass : ∑ j, b j = 1)
    (hε : Summable run.tolerance) {τ : ℝ} (hτ : 1 < τ)
    (hTail : Summable (fun k => squareTail run.tolerance k ^ (1 - 1 / τ))) :
    ∃ (hne : (transport a b).Nonempty) (ω valueLimit : ℝ) (p : Plan ι κ),
      0 < ω ∧ Theorem22 run hne ω valueLimit p := by
  let G : Plan ι κ →L[ℝ] Plan ι κ := (-2 : ℝ) • gwOperator cx cy
  have hG : G.toLinearMap.IsSymmetric :=
    (gwOperator_symmetric hx hy).smul (c := (-2 : ℝ)) rfl
  have hval : (objective cx cy hx hy).value = quadraticValue G := by
    funext p
    change -⟪gwOperator cx cy p, p⟫_ℝ = ⟪(-2 : ℝ) • gwOperator cx cy p, p⟫_ℝ / 2
    rw [real_inner_smul_left]
    ring
  exact theorem_2_2_quadratic run hγ ha hb haMass hbMass hε G hG hval rfl hτ hTail

end GWIPG
