module

public import GWIPG.ExactDescent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace GWIPG

/-- 备注 2.2 的容差序列。 -/
def powerTolerance (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-α)

theorem powerTolerance_nonneg (α : ℝ) (k : ℕ) : 0 ≤ powerTolerance α k :=
  Real.rpow_nonneg (by positivity) _

theorem powerTolerance_summable {α : ℝ} (hα : 1 < α) : Summable (powerTolerance α) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hα))
  change Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-α))
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem powerTolerance_scaled_square_le {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 0 < n) :
    (2 * α - 1) * powerTolerance α n ^ 2 ≤
      (n : ℝ) ^ (1 - 2 * α) - ((n : ℝ) + 1) ^ (1 - 2 * α) := by
  let x : ℝ := n
  let q : ℝ := 1 - 2 * α
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hc : ContinuousOn (fun u : ℝ => u ^ q) (Set.Icc x (x + 1)) := by
    intro u hu
    exact (Real.continuousAt_rpow_const u q (.inl (hx.trans_le hu.1).ne')).continuousWithinAt
  obtain ⟨u, hu, hd⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ q)
    (fun u => q * u ^ (q - 1)) (show x < x + 1 by linarith) hc
    (fun _ hy => Real.hasDerivAt_rpow_const (.inl (hx.trans hy.1).ne'))
  have hq : q - 1 = -2 * α := by dsimp [q]; ring
  rw [hq, show x + 1 - x = 1 by ring, div_one] at hd
  have hpow : (x + 1) ^ (-2 * α) ≤ u ^ (-2 * α) :=
    Real.rpow_le_rpow_of_nonpos (hx.trans hu.1) hu.2.le (by linarith)
  have hsq : powerTolerance α n ^ 2 = (x + 1) ^ (-2 * α) := by
    change (((x + 1) ^ (-α)) ^ (2 : ℕ)) = _
    rw [← Real.rpow_two, ← Real.rpow_mul (show 0 ≤ x + 1 by positivity)]
    congr 1
    ring
  rw [hsq]
  calc
    _ ≤ (2 * α - 1) * u ^ (-2 * α) := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = _ := by
      change (2 * α - 1) * u ^ (-2 * α) = x ^ q - (x + 1) ^ q
      dsimp only [q] at hd
      nlinarith only [hd]

/-- 备注 2.2 的平方误差尾和界，保留积分比较中的系数。 -/
theorem squareTail_powerTolerance_le {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 0 < k) :
    squareTail (powerTolerance α) k ≤ (k : ℝ) ^ (1 - 2 * α) / (2 * α - 1) := by
  let f (j : ℕ) : ℝ := ((j + k : ℕ) : ℝ) ^ (1 - 2 * α)
  have hf (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (by positivity) _
  have hterm (i : ℕ) : (2 * α - 1) * powerTolerance α (i + k) ^ 2 ≤ f i - f (i + 1) := by
    have hs := powerTolerance_scaled_square_le hα (n := i + k) (by omega)
    have hcast : ((i + k : ℕ) : ℝ) + 1 = ((i + 1 + k : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    simpa only [f, hcast] using hs
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, powerTolerance α (i + k) ^ 2) ≤
      f 0 / (2 * α - 1) := by
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hterm i)
    rw [← Finset.mul_sum, Finset.sum_range_sub'] at hs
    apply (le_div_iff₀ (show 0 < 2 * α - 1 by linarith)).2
    rw [mul_comm]
    exact hs.trans (sub_le_self _ (hf n))
  simpa only [squareTail, f, Nat.zero_add] using
    (Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hsum)

/-- 备注 2.2 的两种衰减指数条件等价。 -/
theorem powerTolerance_exponent_iff {α τ : ℝ} (hτ : 1 < τ) :
    1 < (2 * α - 1) * (1 - 1 / τ) ↔ 1 / 2 + τ / (2 * (τ - 1)) < α := by
  have ht : 0 < τ := zero_lt_one.trans hτ
  have ht' : 0 < τ - 1 := sub_pos.mpr hτ
  have hdiv : 1 - 1 / τ = (τ - 1) / τ := by field_simp [ht.ne']
  have hhalf : τ / (2 * (τ - 1)) = (τ / (τ - 1)) / 2 := by
    field_simp [ht'.ne']
  calc
    1 < (2 * α - 1) * (1 - 1 / τ) ↔ τ < (2 * α - 1) * (τ - 1) := by
      rw [hdiv, ← mul_div_assoc, lt_div_iff₀ ht, one_mul]
    _ ↔ τ / (τ - 1) < 2 * α - 1 := (div_lt_iff₀ ht').symm
    _ ↔ 1 / 2 + τ / (2 * (τ - 1)) < α := by
      rw [hhalf]
      constructor <;> intro h <;> linarith only [h]

/-- 备注 2.2 的幂律容差满足式 (2.8) 的两条级数条件。 -/
theorem powerTolerance_satisfies_2_8 {α τ : ℝ} (hα : 1 < α) (hτ : 1 < τ)
    (hdecay : 1 < (2 * α - 1) * (1 - 1 / τ)) :
    Summable (powerTolerance α) ∧
      Summable (fun k => squareTail (powerTolerance α) k ^ (1 - 1 / τ)) := by
  refine ⟨powerTolerance_summable hα, ?_⟩
  let r : ℝ := 1 - 1 / τ
  have hr : 0 ≤ r := sub_nonneg.mpr (div_lt_self zero_lt_one hτ).le
  have hp : (1 - 2 * α) * r < -1 := by
    change 1 < (2 * α - 1) * r at hdecay
    nlinarith only [hdecay]
  have hmajor := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  apply (summable_nat_add_iff 1).1
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (squareTail_nonneg _ (k + 1)) _) (fun k => ?_) hmajor
  let x : ℝ := (k + 1 : ℕ)
  let T := squareTail (powerTolerance α) (k + 1)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hbound : T ≤ x ^ (1 - 2 * α) := (squareTail_powerTolerance_le hα (by omega)).trans
    (div_le_self (Real.rpow_nonneg hx _) (by linarith))
  change T ^ r ≤ x ^ ((1 - 2 * α) * r)
  rw [Real.rpow_mul hx]
  exact Real.rpow_le_rpow (squareTail_nonneg _ _) hbound hr

/-- 任意 α > 1 都能选到满足式 (2.8) 的自然数 τ，因此也能选到有理数 τ。 -/
theorem exists_nat_powerTolerance_tau {α : ℝ} (hα : 1 < α) :
    ∃ τ : ℕ, (1 : ℝ) < τ ∧
      Summable (powerTolerance α) ∧
        Summable (fun k => squareTail (powerTolerance α) k ^ (1 - 1 / (τ : ℝ))) := by
  have hα' : 0 < 2 * (α - 1) := by linarith
  obtain ⟨τ, hτ⟩ := exists_nat_gt (1 + 1 / (2 * (α - 1)))
  have ht : (1 : ℝ) < τ := (le_add_of_nonneg_right (one_div_nonneg.mpr hα'.le)).trans_lt hτ
  have ht' : 0 < (τ : ℝ) - 1 := sub_pos.mpr ht
  have hprod : 1 < ((τ : ℝ) - 1) * (2 * (α - 1)) :=
    (div_lt_iff₀ hα').1 (by linarith only [hτ])
  have hgap : 1 / (2 * ((τ : ℝ) - 1)) < α - 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    convert hprod using 1
    ring
  have heq : 1 / 2 + (τ : ℝ) / (2 * ((τ : ℝ) - 1)) = 1 + 1 / (2 * ((τ : ℝ) - 1)) := by
    field_simp [ht'.ne']
    ring
  have hthreshold : 1 / 2 + (τ : ℝ) / (2 * ((τ : ℝ) - 1)) < α := by
    rw [heq]
    linarith only [hgap]
  exact ⟨τ, ht, powerTolerance_satisfies_2_8 hα ht ((powerTolerance_exponent_iff ht).2 hthreshold)⟩

/-- 备注 2.2 的一组具体参数。 -/
theorem powerTolerance_example :
    Summable (powerTolerance (11 / 10)) ∧
      Summable (fun k => squareTail (powerTolerance (11 / 10)) k ^ (1 - 1 / (8 : ℝ))) :=
  powerTolerance_satisfies_2_8 (by norm_num) (by norm_num) (by norm_num)

end GWIPG
