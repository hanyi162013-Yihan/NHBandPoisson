module

public import NHBandPoisson.CrossoverBulkScalarFactorProductEnvelope

/-! The retained scalar envelope gives arbitrary even moments under
the same three independent tilted reference laws. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 5000000 in
theorem lintegral_crossoverBulkRetainedScalarFactor_even_pow_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (J→M)) (ν : Measure Ω)
    (κ : Measure (Fin l→X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    (Y : Ω→J→M) (hY : Measurable Y)
    (A : Set ((J→M)×(Ω×(Fin l→X))))
    (f : (J→M)×(Ω×(Fin l→X))→ℂ) {H : ℝ} (hH : 0≤H)
    (m : ℕ) (hm : 0<m)
    (hRad : ∀ z∈A,∀ i,‖z.1 i-1‖≤1)
    (hEnv : ∀ z∈A,‖f z‖≤Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y z.2.1) i)^2))
    {R U P : ℝ≥0∞}
    (hR : (∫⁻ x,ENNReal.ofReal (Real.exp ((2*((m:ℝ)*H))*ginibreWishartFieldClippedOperatorEnergy x)) ∂μ)≤R)
    (hU : (∫⁻ x,ENNReal.ofReal (Real.exp ((4*((m:ℝ)*H))*∑ i,‖Y x i‖^2)) ∂ν)≤U)
    (hP : (∫⁻ x,ENNReal.ofReal (Real.exp ((6*((m:ℝ)*H))*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂κ)≤P) :
    (∫⁻ z,ENNReal.ofReal (‖A.indicator f z‖^(2*m)) ∂μ.prod (ν.prod κ))≤2*(R*(U*P)) := by
  let fm (z : (J→M)×(Ω×(Fin l→X))) := (f z)^m
  have hf z (hz : z∈A) : ‖fm z‖≤Real.exp (((m:ℝ)*H)*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y z.2.1) i)^2) := by
    unfold fm
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hEnv z hz) m).trans_eq ?_
    rw [← Real.exp_nat_mul,mul_assoc]
  have ha z : ‖A.indicator fm z‖^2=‖A.indicator f z‖^(2*m) := by
    by_cases hz : z∈A
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      unfold fm
      rw [norm_pow,← pow_mul,Nat.mul_comm]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,norm_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_pow (Nat.mul_ne_zero (by decide) hm.ne')]
  have h := lintegral_crossoverBulkRetainedScalarFactor_sq_sub_le (k:=k) μ ν κ Y hY
    A fm 0 (mul_nonneg (Nat.cast_nonneg m) hH) hRad hf hR hU hP (D:=⊤) le_top
  simpa only [sub_zero,ha,norm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,
    zero_mul,add_zero] using h

end NHBandPoisson
