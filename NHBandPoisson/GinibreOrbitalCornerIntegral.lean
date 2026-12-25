module

public import NHBandPoisson.GinibreOrbitalCornerSpectrum

/-! A real nonnegative test of the Haar corner roots integrates against their density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin n ⊕ Fin 1
local notation "V" => (Fin n → ℝ)

theorem continuous_ginibreVandermondeDet :
    Continuous (fun b : V ↦ (Matrix.vandermonde b).det) :=
  (continuous_matrix fun i j ↦ by
    simp only [Matrix.vandermonde_apply]
    fun_prop).matrix_det

theorem integral_ginibreOrbitalCornerRoots (a : I → ℝ) (ha : StrictMono a)
    {F : V → ℝ} (hF : Measurable F) (hP : ∀ b, 0 ≤ F b) :
    (∫ u, F (ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u)) ∂complexUnitaryHaar J) =
      (n.factorial:ℝ) * ∫ b in ginibreInterlaceDomain a,
        ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det)*F b := by
  let μ := complexUnitaryHaar J
  let ν := (volume : Measure V).restrict (ginibreInterlaceDomain a)
  let G (u : ComplexUnitary J) := F (ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u))
  let D (b : V) := (Matrix.vandermonde b).det/(Matrix.vandermonde a).det
  have hG : Measurable G := (hF.comp (measurable_ginibreInterlaceRoots a ha)).comp
    measurable_ginibreOrbitalCornerWeightChart
  have hD : Measurable D := (continuous_ginibreVandermondeDet.div_const _).measurable
  have hA : 0 ≤ᵐ[ν] D := by
    filter_upwards [ae_restrict_mem (isOpen_ginibreInterlaceDomain a).measurableSet
      (μ:=(volume : Measure V))] with b hb
    exact div_nonneg (ginibreVandermonde_det_pos b (GinibreStrictInterlace.strictMono hb ha.monotone)).le
      (ginibreVandermonde_det_pos a ha).le
  change (∫ u, G u ∂μ)=(n.factorial:ℝ)*∫ b, D b*F b ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u ↦ hP _) hG.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hA.mono fun b hb ↦ mul_nonneg hb (hP b)) (hD.mul hF).aestronglyMeasurable]
  have h := lintegral_ginibreOrbitalCornerRoots a ha (ENNReal.measurable_ofReal.comp hF)
  change (∫⁻ u, ENNReal.ofReal (G u) ∂μ)=
    (n.factorial:ℝ≥0∞)*(∫⁻ b, ENNReal.ofReal (D b)*ENNReal.ofReal (F b) ∂ν) at h
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  congr 1
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hA] with b hb
  exact (ENNReal.ofReal_mul hb).symm

end NHBandPoisson
