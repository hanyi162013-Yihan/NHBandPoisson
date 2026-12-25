module

public import NHBandPoisson.CrossoverSourceCompactOrbitalAverage
public import NHBandPoisson.CrossoverCompactBridgePathRange

/-! The continuous decoded orbital exponent is uniformly bounded over
all finite compact bridges, including their interpolation intervals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin k)

set_option maxHeartbeats 8500000 in
theorem norm_crossoverSourceCompactOrbitalIntegral_interpolated_le
    {k : ℕ} (D : M[k]) (l : ℕ) (x : Fin (l + 1) → G[k]) :
    ‖crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D
      (crossoverSourceCompactPathDecode (crossoverCompactBridgeInterpolatedPath l x)))‖ ≤
      (k : ℝ) * ‖D‖^2 * (‖crossoverSourceCompactMatrixDecode k‖ * Real.sqrt k)^2 := by
  let u := crossoverSourceCompactPathDecode (crossoverCompactBridgeInterpolatedPath l x)
  let B := ‖crossoverSourceCompactMatrixDecode k‖ * Real.sqrt k
  have hB : 0 ≤ B := by unfold B; positivity
  have hU (s : unitInterval) : ‖u s‖ ≤ B := by
    change ‖crossoverSourceCompactMatrixDecode k (crossoverCompactBridgeInterpolatedPath l x s)‖ ≤ B
    exact ((crossoverSourceCompactMatrixDecode k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_crossoverCompactBridgeInterpolatedPath_le x s) (norm_nonneg _))
  have hPoint (s : unitInterval) : ‖(crossoverSourceCompactOrbitalReadout D u) s‖ ≤ (k : ℝ) * ‖D‖^2 * B^2 := by
    change ‖((u s)ᴴ * D * u s * Dᴴ).trace‖ ≤ _
    have hTrace (A : M[k]) : ‖A.trace‖ ≤ (k : ℝ) * ‖A‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm A i i)).trans_eq
        (by simp [nsmul_eq_mul])
    rw [mul_assoc (k : ℝ)]
    refine (hTrace _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hU' : ‖(u s)ᴴ‖ ≤ B := by simpa only [Matrix.l2_opNorm_conjTranspose] using hU s
    have h1 : ‖(u s)ᴴ * D‖ ≤ B * ‖D‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hU' (norm_nonneg _))
    have h2 : ‖(u s)ᴴ * D * u s‖ ≤ (B * ‖D‖) * B :=
      (norm_mul_le _ _).trans (mul_le_mul h1 (hU s) (norm_nonneg _) (by positivity))
    have h3 := (norm_mul_le ((u s)ᴴ * D * u s) Dᴴ).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg Dᴴ))
    rw [Matrix.l2_opNorm_conjTranspose] at h3
    exact h3.trans_eq (by ring)
  unfold crossoverSourcePathIntegral
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ (crossoverSourceCompactOrbitalReadout D u) (projIcc 0 1 zero_le_one s))
    (a := 0) (b := 1) (fun s _ ↦ hPoint (projIcc 0 1 zero_le_one s))
  simpa using h

theorem continuous_crossoverSourcePathIntegral :
    Continuous crossoverSourcePathIntegral := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hf : IntervalIntegrable (fun s ↦ f (p s)) MeasureTheory.volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun s ↦ g (p s)) MeasureTheory.volume 0 1 :=
    (g.continuous.comp continuous_projIcc).intervalIntegrable _ _
  unfold crossoverSourcePathIntegral
  rw [← intervalIntegral.integral_sub hf hg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ (f-g) (p s)) (a := 0) (b := 1)
    (fun s _ ↦ ContinuousMap.norm_coe_le_norm (f-g) (p s))
  simpa using h

end NHBandPoisson
