module

public import NHBandPoisson.GinibreCayleyVolumeRecurrence
public import NHBandPoisson.GinibreExponentialHaarRestrict
public import NHBandPoisson.GinibreFlatCompactAsymptotic
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! The exact Cayley mass identifies the probability Haar density in
Frobenius coordinates with the flat compact saddle constant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem ginibreCayleyUnitaryMeasure_univ_zero :
    ginibreCayleyUnitaryMeasure 0 univ = 1 := by
  rw [ginibreCayleyUnitaryMeasure,Measure.map_apply measurable_ginibreCayleyCoordinateUnitary MeasurableSet.univ,
    preimage_univ,ginibreCayleyCoordinateMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h (x : Fin 0 × Fin 0 → ℝ) : ginibreCayleyCoordinateDensity x=1 := by
    simp [ginibreCayleyCoordinateDensity,ginibreCayleyDensity]
  simp_rw [h,lintegral_const,one_mul]
  rw [volume_pi,Measure.pi_univ]
  exact Finset.prod_of_isEmpty _

theorem ginibreCayleyUnitaryMeasure_univ_toReal_pos (k : ℕ) :
    0 < (ginibreCayleyUnitaryMeasure k univ).toReal := by
  let μ := ginibreCayleyUnitaryMeasure k
  have : IsFiniteMeasure μ := ginibreCayleyUnitaryMeasure_finite k
  exact ENNReal.toReal_pos (ginibreCayleyUnitaryMeasure_univ_ne_zero k) (measure_ne_top μ _)

theorem log_ginibreCayleyUnitaryMeasure_univ (k : ℕ) :
    Real.log ((ginibreCayleyUnitaryMeasure k univ).toReal) =
      (k:ℝ)*((k:ℝ)+1)/2*Real.log Real.pi -
        (k:ℝ)*((k:ℝ)-1)/2*Real.log 4-ginibreFlatLogFactorialConstant k := by
  induction k with
  | zero =>
    rw [ginibreCayleyUnitaryMeasure_univ_zero]
    simp [ginibreFlatLogFactorialConstant]
  | succ k ih =>
    rw [ginibreCayleyUnitaryMeasure_univ_succ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (ginibreCayleyUnitaryMeasure_univ_toReal_pos k).ne' (by positivity),ih,
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    simp only [ginibreFlatLogFactorialConstant,Finset.sum_range_succ,Nat.cast_succ]
    ring

theorem ginibreNormalizedExponentialDensity_zero_eq_flatCompactConstant (k : ℕ) :
    (ginibreNormalizedExponentialDensity (k:=k) 0).toReal /
      (2:ℝ)^(Fintype.card (FlagLowerEntry k)) = ginibreFlatCompactVolumeConstant k := by
  let m := (ginibreCayleyUnitaryMeasure k univ).toReal
  have hm : 0 < m := ginibreCayleyUnitaryMeasure_univ_toReal_pos k
  let b := Fintype.card (FlagLowerEntry k)
  have hb : (b:ℝ)=(k:ℝ)*((k:ℝ)-1)/2 := by
    have h := card_ginibreHermitianComponent k
    simp only [GinibreHermitianComponent,Fintype.card_sum,Fintype.card_fin] at h
    have hReal : (k:ℝ)+(b:ℝ)+b=(k:ℝ)*k := by exact_mod_cast (show k+b+b=k*k by omega)
    nlinarith only [hReal]
  unfold ginibreNormalizedExponentialDensity ginibreFlatCompactVolumeConstant
  rw [ginibreExponentialChartDensity_zero,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  change m⁻¹*(1/2:ℝ)^(k*k)/(2:ℝ)^b=_
  have hL : 0 < m⁻¹*(1/2:ℝ)^(k*k)/(2:ℝ)^b := by positivity
  have hR : 0 < Real.exp (ginibreFlatLogFactorialConstant k-
    (k:ℝ)*((k:ℝ)+1)/2*Real.log (2*Real.pi)) := Real.exp_pos _
  apply Real.log_injOn_pos hL hR
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_inv,Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num),
    Real.log_one,zero_sub,Real.log_exp,Real.log_mul (by norm_num) Real.pi_ne_zero,
    show Real.log m=_ from log_ginibreCayleyUnitaryMeasure_univ k,
    show Real.log (4:ℝ)=2*Real.log 2 by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
      norm_num,hb,Nat.cast_mul]
  ring

end NHBandPoisson
