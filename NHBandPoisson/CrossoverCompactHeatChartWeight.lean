module

public import NHBandPoisson.CrossoverCompactHeatCoordinateVolume
public import NHBandPoisson.GinibreSpectralHeatBridge

/-! The Gaussian chart factor exactly matches the heat kernel times
the exponential Haar density after the Frobenius coordinate change. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => (Fin k×Fin k)
local notation "V" => (I→ℝ)

theorem continuous_crossoverCompactHeatCoordinates (t : ℝ) :
    Continuous (crossoverCompactHeatCoordinates (k:=k) t) :=
  continuous_pi fun p ↦ (continuous_const.mul (continuous_const.mul (continuous_apply p)))

theorem crossoverCompactFrobeniusWeight_pos (p : I) : 0<crossoverCompactFrobeniusWeight p := by
  unfold crossoverCompactFrobeniusWeight
  split_ifs <;> positivity

theorem bijective_crossoverCompactHeatCoordinates {t : ℝ} (ht : 0<t) :
    Function.Bijective (crossoverCompactHeatCoordinates (k:=k) t) := by
  have hKey (p : I) : 0<crossoverCompactFrobeniusWeight p*Real.sqrt t :=
    mul_pos (crossoverCompactFrobeniusWeight_pos p) (Real.sqrt_pos.mpr ht)
  have hRead (x : V) (p : I) : crossoverCompactHeatCoordinates t x p =
      (crossoverCompactFrobeniusWeight p*Real.sqrt t)*x p := by
    unfold crossoverCompactHeatCoordinates
    ring
  constructor
  · intro x y h
    funext p
    have h₀ := congrFun h p
    rw [hRead,hRead] at h₀
    exact mul_left_cancel₀ (hKey p).ne' h₀
  · intro y
    refine ⟨fun p ↦ y p/(crossoverCompactFrobeniusWeight p*Real.sqrt t),?_⟩
    funext p
    rw [hRead,mul_div_cancel₀ _ (hKey p).ne']

theorem lintegral_crossoverCompactHeatCoordinates {t : ℝ} (ht : 0<t)
    (f : V→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y,f y) = ENNReal.ofReal (∏ p : I,crossoverCompactFrobeniusWeight p*Real.sqrt t)*
      ∫⁻ x,f (crossoverCompactHeatCoordinates t x) := by
  have hJ : 0<(∏ p : I,crossoverCompactFrobeniusWeight p*Real.sqrt t) :=
    Finset.prod_pos fun p _ ↦ mul_pos (crossoverCompactFrobeniusWeight_pos p) (Real.sqrt_pos.mpr ht)
  rw [← lintegral_map hf (continuous_crossoverCompactHeatCoordinates (k:=k) t).measurable,
    map_crossoverCompactHeatCoordinates_volume ht,lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc,← ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',ENNReal.ofReal_one,one_mul]

set_option maxHeartbeats 3900000 in
theorem crossoverCompactHeatChartDensity_eq (t : ℝ) (ht : 0<t) (x : V) :
    let y := crossoverCompactHeatCoordinates t x
    let E := ∑ p,x p^2
    let J := ∏ p : I,crossoverCompactFrobeniusWeight p*Real.sqrt t
    ENNReal.ofReal J*(ginibreNormalizedExponentialDensity y*
      ginibreSpectralHeatKernel k t (ginibreHermitianCoordinateExp y)) =
      (ginibreStandardGaussianFactor^(k*k)*ENNReal.ofReal (Real.exp (-E/2)))*
        ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x) := by
  intro y E J
  let D := ginibreExponentialChartDensity (k:=k)
  let C := (ginibreCayleyUnitaryMeasure k Set.univ)⁻¹
  let K := ginibreUnitaryHeatReal k t (ginibreHermitianCoordinateExp y)
  let P := ginibreHeatGaussianPrefactor k t
  have hP : 0<P := ginibreHeatGaussianPrefactor_pos k t ht
  have hJ : 0<J := Finset.prod_pos fun p _ ↦
    mul_pos (crossoverCompactFrobeniusWeight_pos p) (Real.sqrt_pos.mpr ht)
  have hD (v : V) : 0≤D v := by unfold D ginibreExponentialChartDensity ginibreCayleyDensity; positivity
  have hD₀ : 0<D 0 := by unfold D; rw [ginibreExponentialChartDensity_zero]; positivity
  have hC : C≠⊤ := ENNReal.inv_ne_top.mpr (ginibreCayleyUnitaryMeasure_univ_ne_zero k)
  have hK : 0≤K := ginibreUnitaryHeatReal_nonneg t ht _
  have hRel : 0≤crossoverCompactHeatGaussianDensity t x :=
    mul_nonneg (div_nonneg hK (mul_nonneg hP.le (Real.exp_nonneg _))) (div_nonneg (hD y) hD₀.le)
  have hN : (ginibreNormalizedExponentialDensity (k:=k) 0).toReal=C.toReal*D 0 := by
    rw [ginibreNormalizedExponentialDensity,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hD 0)]
  have hCoeff := crossoverCompactHeatCoordinateVolume_mul_prefactor k ht
  change J*(ginibreNormalizedExponentialDensity (k:=k) 0).toReal*P=_ at hCoeff
  rw [hN] at hCoeff
  change ENNReal.ofReal J*((C*ENNReal.ofReal (D y))*ENNReal.ofReal K)=_
  rw [← ENNReal.ofReal_toReal hC,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (hD y)),← ENNReal.ofReal_mul hJ.le]
  let a := (Real.sqrt (2*Real.pi))⁻¹
  have ha : 0≤a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  change _=(ENNReal.ofReal a)^(k*k)*ENNReal.ofReal (Real.exp (-E/2))*
    ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x)
  rw [← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (pow_nonneg ha _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ha _) (Real.exp_nonneg _))]
  apply congrArg ENNReal.ofReal
  change _ = a^(k*k)*Real.exp (-E/2)*crossoverCompactHeatGaussianDensity t x
  dsimp only [a]
  rw [← hCoeff]
  change J*(C.toReal*D y*K) =
    (J*(C.toReal*D 0)*P*Real.exp (-E/2))*(K/(P*Real.exp (-E/2))*(D y/D 0))
  field_simp [hP.ne',hD₀.ne',(Real.exp_pos (-E/2)).ne']

end NHBandPoisson
