module

public import NHBandPoisson.AmplitudeVariancePerturbation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Relative changes in the shares perturb the amplitude form with a
coefficient proportional to the square root of the spectral weight. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem one_add_mul_exp_sub_one_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    1 + a * (Real.exp x - 1) ≤ Real.exp ((1 + a) * x) := by
  have hK : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  have hs : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx)
  have h := one_add_mul_self_le_rpow_one_add (s := Real.exp x - 1) (by linarith only [hs]) hK
  rw [show 1 + (Real.exp x - 1) = Real.exp x by ring, ← Real.exp_mul, mul_comm x] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hs)).trans h

private theorem sq_add_shift_sq_le {x y t : ℝ} (ht : 0 ≤ t) :
    x ^ 2 + (y + t * x) ^ 2 ≤ (1 + t) ^ 2 * (x ^ 2 + y ^ 2) := by
  have h := mul_nonneg ht (sq_nonneg (x - y))
  have h' := mul_nonneg ht (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have h'' := mul_nonneg (sq_nonneg t) (sq_nonneg y)
  nlinarith only [h, h', h'']

theorem amplitudeForm_le_of_relative_share_bounds {I : Type*} [Fintype I] {p q : I → ℝ}
    (d : I → ℂ) (hq : ∀ i, 0 ≤ q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν)
    (hpq : ∀ i, p i ≤ Real.exp a * q i) (hqp : ∀ i, q i ≤ Real.exp a * p i)
    (k : I) (z ξ : ℂ) :
    amplitudeForm p d ν k z ξ ≤ Real.exp ((3 + 2 * Real.sqrt ν * ‖z‖) * a) *
      amplitudeForm q d ν k z ξ := by
  let R := Real.exp a
  let X := Real.sqrt (amplitudeVariance q d)
  let B := Real.sqrt (ν * q k)
  let Y := B * ‖z * amplitudeMean q d - ξ‖
  let M := Real.sqrt ν * ‖z‖
  let t := M * (R - 1)
  have hR₁ : 1 ≤ R := Real.one_le_exp ha
  have hR : 0 ≤ R := (Real.exp_pos a).le
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hXX : X ^ 2 = amplitudeVariance q d := Real.sq_sqrt (amplitudeVariance_nonneg q d hq hq₁)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBB : B ^ 2 = ν * q k := Real.sq_sqrt (mul_nonneg hν (hq k))
  have hY : 0 ≤ Y := mul_nonneg hB (norm_nonneg _)
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have ht : 0 ≤ t := mul_nonneg hM (sub_nonneg.mpr hR₁)
  have hqk : q k ≤ 1 := by
    rw [← hq₁]
    exact Finset.single_le_sum (fun i _ ↦ hq i) (Finset.mem_univ k)
  have hBν : B ≤ Real.sqrt ν := Real.sqrt_le_sqrt
    ((mul_le_mul_of_nonneg_left hqk hν).trans_eq (mul_one ν))
  have hΔ := norm_amplitudeMean_sub_le_of_share_le d hp₁ hq₁ hq hR₁ hpq hqp
  have hMean : ‖z * amplitudeMean p d - ξ‖ ≤
      ‖z * amplitudeMean q d - ξ‖ + ‖z‖ * ((R - 1) * X) := by
    rw [show z * amplitudeMean p d - ξ =
      (z * amplitudeMean q d - ξ) + z * (amplitudeMean p d - amplitudeMean q d) by ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hΔ (norm_nonneg _)))
  have hMean' : B * ‖z * amplitudeMean p d - ξ‖ ≤ Y + t * X := by
    refine (mul_le_mul_of_nonneg_left hMean hB).trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_right hBν
      (mul_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hR₁) hX))).trans_eq (by unfold t M; ring)
  have hMeanSq := pow_le_pow_left₀ (mul_nonneg hB (norm_nonneg _)) hMean' 2
  have hQ : X ^ 2 + Y ^ 2 = amplitudeForm q d ν k z ξ := by
    unfold Y amplitudeForm
    rw [hXX, mul_pow, hBB]
  have hQ₀ : 0 ≤ amplitudeForm q d ν k z ξ := hQ ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCov := amplitudeVariance_le_of_share_le d hp₁ hq₁ hpq
  have hCoeff : ν * p k ≤ R * (ν * q k) := by
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hpq k) hν
  have hExp : 1 + t ≤ Real.exp ((1 + M) * a) := one_add_mul_exp_sub_one_le hM ha
  have hExpSq := pow_le_pow_left₀ (add_nonneg zero_le_one ht) hExp 2
  calc
    _ ≤ R * (X ^ 2 + (B * ‖z * amplitudeMean p d - ξ‖) ^ 2) := by
      unfold amplitudeForm
      rw [hXX, mul_pow, hBB, mul_add, ← mul_assoc R (ν * q k)]
      exact add_le_add hCov (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _))
    _ ≤ R * (X ^ 2 + (Y + t * X) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hMeanSq) hR
    _ ≤ R * ((1 + t) ^ 2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (sq_add_shift_sq_le ht) hR
    _ ≤ R * (Real.exp ((1 + M) * a) ^ 2 * amplitudeForm q d ν k z ξ) := by
      rw [hQ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpSq hQ₀) hR
    _ = _ := by
      unfold R
      rw [show (Real.exp ((1 + M) * a)) ^ 2 = Real.exp (2 * ((1 + M) * a)) by
        rw [pow_two, ← Real.exp_add]; congr 1; ring,
        ← mul_assoc, ← Real.exp_add]
      unfold M
      congr 2
      ring

end NHBandPoisson
