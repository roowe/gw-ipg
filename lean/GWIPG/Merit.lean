module

public import GWIPG.ConstrainedSubdifferential
public import GWIPG.QuadraticGap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace GWIPG

variable {α F : Type*} [Fintype α] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ α

abbrev MeritSpace (α : Type*) := WithLp 2 (EuclideanSpace ℝ α × ℝ)

def meritDomain (A : V →L[ℝ] F) (r : F) : Set (MeritSpace α) :=
  (WithLp.fstL 2 ℝ V ℝ) ⁻¹' nonnegativeFibre A r ∩ (WithLp.sndL 2 ℝ V ℝ) ⁻¹' Ici 0

omit [Fintype α] in
theorem mem_meritDomain {A : V →L[ℝ] F} {r : F} {x : MeritSpace α} :
    x ∈ meritDomain A r ↔ x.fst ∈ nonnegativeFibre A r ∧ 0 ≤ x.snd := Iff.rfl

omit [Fintype α] in
theorem meritDomain_convex (A : V →L[ℝ] F) (r : F) : Convex ℝ (meritDomain A r) :=
  ((nonnegativeFibre_convex A r).linear_preimage (WithLp.fstL 2 ℝ V ℝ).toLinearMap).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (WithLp.sndL 2 ℝ V ℝ).toLinearMap)

omit [Fintype α] in
theorem meritDomain_closed (A : V →L[ℝ] F) (r : F) : IsClosed (meritDomain A r) :=
  ((nonnegativeFibre_closed A r).preimage (WithLp.fstL 2 ℝ V ℝ).continuous).inter
    (isClosed_Ici.preimage (WithLp.sndL 2 ℝ V ℝ).continuous)

def meritSmooth (G : V →L[ℝ] V) (τ : ℝ) (x : MeritSpace α) : ℝ :=
  quadraticValue G x.fst + x.snd ^ τ / τ

def meritGradient (G : V →L[ℝ] V) (τ : ℝ) (x : MeritSpace α) : MeritSpace α :=
  WithLp.toLp 2 (G x.fst, x.snd ^ (τ - 1))

/-- 式 (C.1)。约束集外的值为正无穷。 -/
def meritFunction (A : V →L[ℝ] F) (r : F) (G : V →L[ℝ] V) (τ : ℝ)
    (x : MeritSpace α) : WithTop ℝ :=
  extendedOn (meritDomain A r) (meritSmooth G τ) x

theorem meritFunction_proper {A : V →L[ℝ] F} {r : F} (h : (nonnegativeFibre A r).Nonempty)
    (G : V →L[ℝ] V) (τ : ℝ) : ∃ x : MeritSpace α, meritFunction A r G τ x ≠ ⊤ := by
  obtain ⟨p, hp⟩ := h
  refine ⟨WithLp.toLp 2 (p, 0), ?_⟩
  rw [meritFunction, extendedOn_of_mem (mem_meritDomain.mpr ⟨hp, le_rfl⟩)]
  exact WithTop.coe_ne_top

theorem meritFunction_closed (A : V →L[ℝ] F) (r : F) (G : V →L[ℝ] V) {τ : ℝ} (hτ : 0 ≤ τ) :
    LowerSemicontinuous (meritFunction A r G τ) := by
  apply extendedOn_lowerSemicontinuous (meritDomain_closed A r)
  have hfst := (WithLp.fstL 2 ℝ V ℝ).continuous
  have hsnd := (WithLp.sndL 2 ℝ V ℝ).continuous
  exact (((G.continuous.inner continuous_id).div_const 2).comp hfst).add
    (((Real.continuous_rpow_const hτ).comp hsnd).div_const τ)

/-- 有理指数时，式 (C.1) 的有限值图可写成多项式等式和不等式。 -/
theorem meritFunction_rational_graph (A : V →L[ℝ] F) (r : F) (G : V →L[ℝ] V)
    (m n : ℕ) (hn : 0 < n) (hτ : 1 < (m : ℝ) / n) (x : MeritSpace α) (v : ℝ) :
    let τ := (m : ℝ) / n
    let u := τ * (v - quadraticValue G x.fst)
    meritFunction A r G τ x = ↑v ↔ x ∈ meritDomain A r ∧ 0 ≤ u ∧ u ^ n = x.snd ^ m := by
  let τ := (m : ℝ) / n
  let u := τ * (v - quadraticValue G x.fst)
  change meritFunction A r G τ x = ↑v ↔ x ∈ meritDomain A r ∧ 0 ≤ u ∧ u ^ n = x.snd ^ m
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  have hτn : τ * (n : ℝ) = m := div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  have hpow (hx : x ∈ meritDomain A r) : (x.snd ^ τ) ^ n = x.snd ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mem_meritDomain.mp hx).2, hτn, Real.rpow_natCast]
  rw [meritFunction, extendedOn_eq_coe_iff]
  constructor
  · rintro ⟨hx, hv⟩
    change quadraticValue G x.fst + x.snd ^ τ / τ = v at hv
    have hu : u = x.snd ^ τ := by
      dsimp [u]
      rw [← hv, add_sub_cancel_left, ← mul_div_assoc, mul_comm τ, mul_div_cancel_right₀ _ hτ₀.ne']
    exact ⟨hx, hu.symm ▸ Real.rpow_nonneg (mem_meritDomain.mp hx).2 _, hu.symm ▸ hpow hx⟩
  · rintro ⟨hx, hu, heq⟩
    have hu' : u = x.snd ^ τ :=
      (pow_left_inj₀ hu (Real.rpow_nonneg (mem_meritDomain.mp hx).2 _) hn.ne').mp (heq.trans (hpow hx).symm)
    have hv : v - quadraticValue G x.fst = x.snd ^ τ / τ :=
      (eq_div_iff hτ₀.ne').mpr (by simpa only [u, mul_comm] using hu')
    refine ⟨hx, ?_⟩
    change quadraticValue G x.fst + x.snd ^ τ / τ = v
    linarith only [hv]

omit [Fintype α] in
theorem meritGradient_continuous (G : V →L[ℝ] V) {τ : ℝ} (hτ : 1 ≤ τ) :
    Continuous (meritGradient G τ) := by
  apply (WithLp.prod_continuous_toLp 2 V ℝ).comp
  exact (G.continuous.comp (WithLp.fstL 2 ℝ V ℝ).continuous).prodMk
    ((Real.continuous_rpow_const (sub_nonneg.mpr hτ)).comp (WithLp.sndL 2 ℝ V ℝ).continuous)

private theorem hasDerivAt_meritPower {τ : ℝ} (hτ : 1 < τ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ τ / τ) (t ^ (τ - 1)) t := by
  simpa only [mul_div_cancel_left₀ _ (ne_of_gt (zero_lt_one.trans hτ))] using
    (Real.hasDerivAt_rpow_const (x := t) (p := τ) (.inr hτ.le)).div_const τ

theorem meritSmooth_hasGradientAt (G : V →L[ℝ] V) (hG : G.toLinearMap.IsSymmetric)
    {τ : ℝ} (hτ : 1 < τ) (x : MeritSpace α) :
    HasGradientAt (meritSmooth G τ) (meritGradient G τ x) x := by
  let P := WithLp.fstL 2 ℝ V ℝ
  let T := WithLp.sndL 2 ℝ V ℝ
  have hq := (((G.comp P).hasFDerivAt (x := x)).inner ℝ P.hasFDerivAt).mul_const ((2 : ℝ)⁻¹)
  have ht := (hasDerivAt_meritPower hτ x.snd).comp_hasFDerivAt x T.hasFDerivAt
  have heq : meritSmooth G τ = fun y : MeritSpace α => ⟪G y.fst, y.fst⟫_ℝ * (2 : ℝ)⁻¹ +
      y.snd ^ τ / τ := by
    funext y
    rw [meritSmooth, quadraticValue, div_eq_mul_inv ⟪G y.fst, y.fst⟫_ℝ]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  refine (hq.add ht).congr_fderiv ?_
  ext y
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (⟪G x.fst, y.fst⟫_ℝ + ⟪G y.fst, x.fst⟫_ℝ) +
    x.snd ^ (τ - 1) * y.snd = ⟪meritGradient G τ x, y⟫_ℝ
  have hsym : ⟪G y.fst, x.fst⟫_ℝ = ⟪G x.fst, y.fst⟫_ℝ :=
    (hG y.fst x.fst).trans (real_inner_comm (G x.fst) y.fst)
  rw [hsym, WithLp.prod_inner_apply]
  change (2 : ℝ)⁻¹ * (⟪G x.fst, y.fst⟫_ℝ + ⟪G x.fst, y.fst⟫_ℝ) +
    x.snd ^ (τ - 1) * y.snd = ⟪G x.fst, y.fst⟫_ℝ + ⟪x.snd ^ (τ - 1), y.snd⟫_ℝ
  rw [Real.inner_apply]
  ring

theorem mem_limitingSubdifferential_merit {A : V →L[ℝ] F} {r : F} {G : V →L[ℝ] V}
    (hG : G.toLinearMap.IsSymmetric) {τ : ℝ} (hτ : 1 < τ) {x d : MeritSpace α} :
    d ∈ limitingSubdifferential (meritFunction A r G τ) x ↔
      x ∈ meritDomain A r ∧ ∀ y ∈ meritDomain A r, ⟪d - meritGradient G τ x, y - x⟫_ℝ ≤ 0 :=
  mem_limitingSubdifferential_extendedOn (meritDomain_convex A r)
    (meritSmooth_hasGradientAt G hG hτ) (meritGradient_continuous G hτ.le)

/-- 式 (C.1) 的任一次梯度控制两部分的可行方向梯度。 -/
theorem merit_subgradient_norm_bounds {A : V →L[ℝ] F} {r : F} {G : V →L[ℝ] V}
    (hG : G.toLinearMap.IsSymmetric) {τ : ℝ} (hτ : 1 < τ) {x d : MeritSpace α}
    (hd : d ∈ limitingSubdifferential (meritFunction A r G τ) x) :
    ‖activeFaceGradient A G x.fst‖ ≤ ‖d‖ ∧ x.snd ^ (τ - 1) ≤ ‖d‖ := by
  obtain ⟨hx, hnormal⟩ := (mem_limitingSubdifferential_merit hG hτ).mp hd
  obtain ⟨hp, ht⟩ := mem_meritDomain.mp hx
  let W := faceDirections A (positiveSupport x.fst)
  let z := x.fst + (d.fst - G x.fst)
  have hdiff : z - x.fst = d.fst - G x.fst := by dsimp [z]; abel
  have hproj : ProjectionOn (nonnegativeFibre A r) z x.fst := by
    refine ⟨hp, fun p hpf => ?_⟩
    have hi := hnormal (WithLp.toLp 2 (p, x.snd)) (mem_meritDomain.mpr ⟨hpf, ht⟩)
    rw [WithLp.prod_inner_apply] at hi
    change ⟪d.fst - G x.fst, p - x.fst⟫_ℝ +
      ⟪d.snd - x.snd ^ (τ - 1), x.snd - x.snd⟫_ℝ ≤ 0 at hi
    simpa only [hdiff, sub_self, inner_zero_right, add_zero] using hi
  have hz := hproj.projected_normal_eq_zero
  change W.starProjection (z - x.fst) = 0 at hz
  rw [hdiff, map_sub] at hz
  have hfg : W.starProjection (G x.fst) = W.starProjection d.fst := (sub_eq_zero.mp hz).symm
  refine ⟨?_, ?_⟩
  · change ‖W.starProjection (G x.fst)‖ ≤ ‖d‖
    rw [hfg]
    exact (W.norm_starProjection_apply_le _).trans (WithLp.norm_fst_le V d)
  · rcases ht.eq_or_lt with ht0 | htpos
    · rw [← ht0, Real.zero_rpow (sub_pos.mpr hτ).ne']
      exact norm_nonneg _
    · have hi := hnormal (WithLp.toLp 2 (x.fst, 0)) (mem_meritDomain.mpr ⟨hp, le_rfl⟩)
      rw [WithLp.prod_inner_apply] at hi
      change ⟪d.fst - G x.fst, x.fst - x.fst⟫_ℝ +
        ⟪d.snd - x.snd ^ (τ - 1), (0 : ℝ) - x.snd⟫_ℝ ≤ 0 at hi
      simp only [sub_self, inner_zero_right, zero_add, Real.inner_apply, zero_sub, mul_neg,
        neg_nonpos] at hi
      have hs := sub_nonneg.mp (nonneg_of_mul_nonneg_left hi htpos)
      have hle : d.snd ≤ ‖d.snd‖ := Real.norm_eq_abs d.snd ▸ le_abs_self d.snd
      exact hs.trans (hle.trans (WithLp.norm_snd_le V d))

end GWIPG
