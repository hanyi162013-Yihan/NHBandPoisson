module

public import NHBandPoisson.OpenPathCompensatedEnergy
public import NHBandPoisson.LogMeanExpCoercivity

/-! The compensated open Gibbs energy controls all increments uniformly
in the chain length, quadratically near zero and linearly in the tails. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem openPathEndpointCompensatedEnergy_ge_huber {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 2 / 3) (u : ℝ) :
    (1 - 3 * q / 2) * (min (u ^ 2) |u| / 198) ≤ openPathEndpointCompensatedEnergy q u := by
  let D := 1 + Real.exp u
  let a := 1 - 3 * q / 2
  have ha : 0 ≤ a := by unfold a; linarith only [hq']
  have hD : 0 < D := by unfold D; positivity
  have hqE := ratioEnergy_sub_ge_logRatio (D := D) (D₀ := 2) hq hD (by norm_num)
  have hLog : min (u ^ 2) |u| / 198 ≤ Real.log (D / 2) - u / 2 := by
    have h := log_mean_exp_sub_mean_ge_pinned
      (show Fintype.card (Fin 2) ≤ 3 by norm_num) (![0, u] : Fin 2 → ℝ) 0 1 (by simp)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Nat.cast_ofNat, Real.exp_zero, zero_add, D] using h
  have h := mul_le_mul_of_nonneg_left hLog ha
  unfold openPathEndpointCompensatedEnergy openPathEndpointEnergy
  simp only [one_mul, zero_mul, Real.exp_zero, show (1 : ℝ) + 1 = 2 by norm_num]
  change a * (min (u ^ 2) |u| / 198) ≤ ratioEnergy q D - ratioEnergy q 2 - ((2 - 3 * q) / 4) * u
  have he : ((2 - 3 * q) / 4) * u = a * (u / 2) := by unfold a; ring
  rw [he]
  change a * Real.log (D / 2) ≤ _ at hqE
  linarith only [h, hqE]

theorem openPathLocalCompensatedEnergy_ge_right_huber {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (u v : ℝ) :
    (1 - q) * (min (v ^ 2) |v| / 198) ≤ openPathLocalCompensatedEnergy q u v := by
  let D := neighborhoodRatio u v
  let a := 1 - q
  have ha : 0 ≤ a := sub_nonneg.mpr hq'
  have hqE := ratioEnergy_sub_ge_logRatio (D := D) (D₀ := 3) hq (neighborhoodRatio_pos u v) (by norm_num)
  have he : (1 - 3 * q / 3) = a := by unfold a; ring
  rw [he] at hqE
  have hLog : min (v ^ 2) |v| / 198 ≤ Real.log (D / 3) - (v - u) / 3 := by
    have h := log_mean_exp_sub_mean_ge_pinned
      (show Fintype.card (Fin 3) ≤ 3 by norm_num) (![0, -u, v] : Fin 3 → ℝ) 0 2 (by simp)
    have hm : (∑ i : Fin 3, (![0, -u, v] : Fin 3 → ℝ) i) / (Fintype.card (Fin 3) : ℝ) = (v - u) / 3 := by
      norm_num [Fin.sum_univ_three]
      ring
    have hD : (∑ i : Fin 3, Real.exp ((![0, -u, v] : Fin 3 → ℝ) i)) / (Fintype.card (Fin 3) : ℝ) = D / 3 := by
      norm_num [Fin.sum_univ_three, D, neighborhoodRatio]
    rw [hm, hD] at h
    exact h
  have h := mul_le_mul_of_nonneg_left hLog ha
  unfold openPathLocalCompensatedEnergy localEnergy
  have h3 : neighborhoodRatio 0 0 = 3 := by norm_num [neighborhoodRatio]
  rw [h3]
  change a * (min (v ^ 2) |v| / 198) ≤ ratioEnergy q D - ratioEnergy q 3 - a / 3 * (v - u)
  linarith only [h, hqE]

/-- A chain-length-independent lower bound on the flat-tangent remainder. -/
theorem openPathCompensatedEnergy_coercive {q r : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) {n : ℕ} (y : Fin (n + 1) → ℝ) :
    ((1 - 3 * q / 2) / 198) * (∑ i, min ((y i) ^ 2) |y i|) ≤ openPathCompensatedEnergy q r y := by
  let H (s : ℝ) := min (s ^ 2) |s|
  let a := (1 - 3 * q / 2) / 198
  have hL : a * H (y 0) ≤ openPathEndpointCompensatedEnergy q (y 0) := by
    have h := openPathEndpointCompensatedEnergy_ge_huber hq hq' (y 0)
    unfold a H
    linarith only [h]
  have hR : 0 ≤ openPathEndpointCompensatedEnergy r (-y (Fin.last n)) :=
    (openPathEndpointEnergy_sub_tangent_nonneg hr hr' _).1
  have hq₁ : q ≤ 1 := by linarith only [hq']
  have hI (j : Fin n) : a * H (y j.succ) ≤ openPathLocalCompensatedEnergy q (y j.castSucc) (y j.succ) := by
    have hC : a ≤ (1 - q) / 198 := by unfold a; linarith only [hq]
    have hH : 0 ≤ H (y j.succ) := le_min (sq_nonneg _) (abs_nonneg _)
    have h := (mul_le_mul_of_nonneg_right hC hH).trans_eq (by
      show (1 - q) / 198 * H (y j.succ) = (1 - q) * (H (y j.succ) / 198)
      ring)
    exact h.trans (openPathLocalCompensatedEnergy_ge_right_huber hq hq₁ (y j.castSucc) (y j.succ))
  change a * (∑ i, (H ∘ y) i) ≤ _
  rw [Fin.sum_univ_succ (H ∘ y), mul_add, Finset.mul_sum, openPathCompensatedEnergy_eq_sum]
  exact (add_le_add hL (Finset.sum_le_sum fun j _ ↦ hI j)).trans (le_add_of_nonneg_right hR)

end NHBandPoisson
