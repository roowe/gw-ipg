module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace GWIPG

theorem rpow_add_le {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 ≤ θ) :
    (x + y) ^ θ ≤ (2 : ℝ) ^ θ * (x ^ θ + y ^ θ) := by
  let m := max x y
  have hm : 0 ≤ m := hx.trans (le_max_left _ _)
  have hle : x + y ≤ 2 * m := by linarith [le_max_left x y, le_max_right x y]
  have hp : m ^ θ ≤ x ^ θ + y ^ θ := by
    rcases le_total x y with h | h
    · rw [show m = y from max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
    · rw [show m = x from max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
  calc
    _ ≤ (2 * m) ^ θ := Real.rpow_le_rpow (add_nonneg hx hy) hle hθ
    _ = (2 : ℝ) ^ θ * m ^ θ := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem energy_rpow_le {e g t B θ r : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hB : 0 ≤ B) (hθ : 1 / 2 ≤ θ) (hr : 0 ≤ r) (hrθ : r ≤ θ)
    (hbound : e ≤ B * (g ^ 2 + t)) :
    e ^ θ ≤ (B ^ θ * (2 : ℝ) ^ θ) * (g + t ^ r) := by
  have hθ₀ : 0 ≤ θ := by linarith
  have hgp : (g ^ 2) ^ θ ≤ g := by
    rw [← Real.rpow_two g, ← Real.rpow_mul hg]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hg hg₁ zero_le_one (show 1 ≤ 2 * θ by linarith)
  have htp : t ^ θ ≤ t ^ r := Real.rpow_le_rpow_of_exponent_ge' ht ht₁ hr hrθ
  calc
    _ ≤ (B * (g ^ 2 + t)) ^ θ := Real.rpow_le_rpow he hbound hθ₀
    _ = B ^ θ * (g ^ 2 + t) ^ θ := Real.mul_rpow hB (by positivity)
    _ ≤ B ^ θ * ((2 : ℝ) ^ θ * ((g ^ 2) ^ θ + t ^ θ)) :=
      mul_le_mul_of_nonneg_left (rpow_add_le (sq_nonneg _) ht hθ₀) (Real.rpow_nonneg hB _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add hgp htp) (by positivity)

private theorem weighted_power_decrease {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) * (s - t) ≤ s ^ θ * (s ^ (1 - θ) - t ^ (1 - θ)) := by
  have hq : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hweights : θ + (1 - θ) = 1 := by ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ hq hs ht hweights
  have hprod := Real.rpow_add_of_nonneg hs hθ hq
  rw [hweights, Real.rpow_one] at hprod
  rw [mul_sub (s ^ θ), ← hprod]
  nlinarith only [hamgm]

private theorem summable_decreases {u : ℕ → ℝ} (ha : Antitone u) (hu : ∀ n, 0 ≤ u n) :
    Summable (fun n => u n - u (n + 1)) :=
  summable_of_sum_range_le (fun n => sub_nonneg.mpr (ha (Nat.le_succ n))) (fun n => by
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (hu n))

private theorem summable_of_half_recurrence {d e : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (he : ∀ n, 0 ≤ e n) (hsum : Summable e)
    (hstep : ∀ᶠ n in atTop, 2 * d (n + 1) ≤ d n + e n) : Summable d := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hstep
  let v (i : ℕ) := d (i + k)
  let u (i : ℕ) := e (i + k)
  have husum : Summable u := (summable_nat_add_iff k).2 hsum
  refine (summable_nat_add_iff k).1 ((summable_nat_add_iff 1).1 ?_)
  refine summable_of_sum_range_le (c := v 0 + ∑' i, u i)
    (fun n => hd (n + 1 + k)) fun n => ?_
  have hle (i : ℕ) : 2 * v (i + 1) ≤ v i + u i := by
    simpa only [v, u, Nat.add_assoc, Nat.add_comm 1 k] using hk (i + k) (by omega)
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hle i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have htel : (∑ i ∈ Finset.range n, v i) + v n =
      (∑ i ∈ Finset.range n, v (i + 1)) + v 0 :=
    (Finset.sum_range_succ v n).symm.trans (Finset.sum_range_succ' v n)
  have hforce := husum.sum_le_tsum (Finset.range n) (fun i _ => he (i + k))
  have hvn : 0 ≤ v n := hd _
  change (∑ i ∈ Finset.range n, v (i + 1)) ≤ v 0 + ∑' i, u i
  linarith only [hs, htel, hforce, hvn]

/-- 从充分下降和序列上的幂次界推出有限长度。 -/
theorem summable_steps_of_power_descent {d e err : ℕ → ℝ} {c θ M : ℝ}
    (hc : 0 < c) (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hM : 0 < M)
    (hd : ∀ n, 0 ≤ d n) (he : ∀ n, 0 ≤ e n)
    (herr : ∀ n, 0 ≤ err n) (hsum : Summable err)
    (hdesc : ∀ n, c * d n ^ 2 ≤ e n - e (n + 1))
    (hpow : ∀ᶠ n in atTop, e (n + 1) ^ θ ≤ M * (d n + err n)) : Summable d := by
  let q := 1 - θ
  have hq : 0 < q := sub_pos.mpr hθ₁
  let φ (n : ℕ) := e n ^ q
  have hφ₀ (n : ℕ) : 0 ≤ φ n := Real.rpow_nonneg (he n) _
  have hφ : Antitone φ := antitone_nat_of_succ_le fun n => by
    have hle : e (n + 1) ≤ e n :=
      sub_nonneg.mp ((mul_nonneg hc.le (sq_nonneg (d n))).trans (hdesc n))
    exact Real.rpow_le_rpow (he (n + 1)) hle hq.le
  let Δ (n : ℕ) := φ (n + 1) - φ (n + 2)
  have hΔ (n : ℕ) : 0 ≤ Δ n := sub_nonneg.mpr (hφ (Nat.le_succ (n + 1)))
  have hsumΔ : Summable Δ := (summable_nat_add_iff 1).2 (summable_decreases hφ hφ₀)
  let scale := M / (q * c)
  have hscale : 0 ≤ scale := div_nonneg hM.le (mul_nonneg hq.le hc.le)
  apply summable_of_half_recurrence hd
    (e := fun n => err n + scale * Δ n)
    (fun n => add_nonneg (herr n) (mul_nonneg hscale (hΔ n)))
    (hsum.add (hsumΔ.mul_left scale))
  filter_upwards [hpow] with n hpn
  have hw := weighted_power_decrease (he (n + 1)) (he (n + 2)) hθ hθ₁.le
  have hb : q * c * d (n + 1) ^ 2 ≤ M * (d n + err n) * Δ n := calc
    _ = q * (c * d (n + 1) ^ 2) := mul_assoc _ _ _
    _ ≤ e (n + 1) ^ θ * Δ n :=
      (mul_le_mul_of_nonneg_left (hdesc (n + 1)) hq.le).trans hw
    _ ≤ _ := mul_le_mul_of_nonneg_right hpn (hΔ n)
  have hsq : d (n + 1) ^ 2 ≤ (scale * Δ n) * (d n + err n) := calc
    _ ≤ (M * (d n + err n) * Δ n) / (q * c) :=
      (le_div_iff₀ (mul_pos hq hc)).2 (by rwa [mul_comm])
    _ = _ := by dsimp [scale]; ring
  have hsum₀ : 0 ≤ (scale * Δ n) + (d n + err n) :=
    add_nonneg (mul_nonneg hscale (hΔ n)) (add_nonneg (hd n) (herr n))
  have hlin : 2 * d (n + 1) ≤ (scale * Δ n) + (d n + err n) := by
    apply le_of_sq_le_sq _ hsum₀
    nlinarith only [hsq, sq_nonneg (scale * Δ n - (d n + err n))]
  linarith only [hlin]

end GWIPG
