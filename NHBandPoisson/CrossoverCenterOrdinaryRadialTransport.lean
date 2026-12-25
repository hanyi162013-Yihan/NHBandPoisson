module

public import NHBandPoisson.CrossoverCenterWishartTiltedTube
public import NHBandPoisson.GinibreFiniteProductDensity
public import NHBandPoisson.ProductGaussianSlices
public import NHBandPoisson.GinibreRedistributedPolarIntegral

/-! The zero-source ordinary determinant powers turn the square
Wishart radial reference into the width-`W` radial reference. -/

@[expose] public noncomputable section

open MeasureTheory Filter Matrix
open scoped ENNReal NNReal BigOperators ComplexOrder

namespace NHBandPoisson

set_option maxHeartbeats 3650000 in
theorem ginibreScaledWishartLaw_withDensity_detPow (k n : ℕ) (w : ℝ≥0) (hw : 0<w) :
    (ginibreScaledWishartLaw w k k).withDensity
      (fun R ↦ ENNReal.ofReal ((R.det.re)^n)) =
    ginibreWishartTiltMass w k n • ginibreScaledWishartLaw w (k+n) k := by
  let d (R : Matrix (Fin k) (Fin k) ℂ) := ENNReal.ofReal ((R.det.re)^n)
  let μ := ginibreScaledWishartLaw w k k
  let ν := ginibreScaledWishartLaw w (k+n) k
  have hd : Measurable d :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow _).measurable.ennreal_ofReal
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ R,f R ∂μ.withDensity d) = ∫⁻ R,f R ∂ginibreWishartTiltMass w k n • ν
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf,lintegral_smul_measure,smul_eq_mul]
  have h := lintegral_ginibreScaledWishart_alignedShift (w:ℝ) 0 (show 0<(w:ℝ) from hw) le_rfl n hf
  simp only [Complex.ofReal_zero,zero_smul,add_zero,mul_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    mul_one] at h
  change (∫⁻ R,d R*f R ∂μ)=_ at h
  simp only [Pi.mul_apply]
  rw [h]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_ginibreScaledWishartLaw_posDef_of_le w hw (Nat.le_add_right k n)] with R hR
  unfold complexWishartTranslatedConeTest
  rw [Complex.ofReal_zero,zero_smul,sub_zero,hermitianMatrixOfCoordinates_readout R hR.isHermitian,
    if_pos hR]

set_option maxHeartbeats 3850000 in
theorem ginibreScaledWishartField_withDensity_centerOrdinary (k l W : ℕ)
    (hW : 0<W) (hk : k+1≤W) :
    let p := W-(k+1)
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    μ.withDensity (crossoverCenterWishartFieldDetPower p) =
      (ginibreWishartTiltMass (W:ℝ) (k+1) p)^(l+1) • ν := by
  intro p μ ν
  let J := Fin (l+1)
  let d (R : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) := ENNReal.ofReal ((R.det.re)^p)
  let μ₀ := ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1)
  let ν₀ := ginibreScaledWishartLaw (W:ℝ) W (k+1)
  let c := ginibreWishartTiltMass (W:ℝ) (k+1) p
  let : IsProbabilityMeasure μ₀ := by
    unfold μ₀ ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff (continuous_id.const_smul (W:ℝ)⁻¹).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  have hd : Measurable d :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow _).measurable.ennreal_ofReal
  have h₀ : (k+1)+p=W := Nat.add_sub_of_le hk
  have hSite : μ₀.withDensity d = c • ν₀ := by
    have h := ginibreScaledWishartLaw_withDensity_detPow (k+1) p (W:ℝ≥0) (by exact_mod_cast hW)
    rw [h₀] at h
    simpa only [NNReal.coe_natCast] using h
  have hc : c≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
  let : IsFiniteMeasure (c • ν₀) := ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact hc.lt_top⟩
  let : IsFiniteMeasure (μ₀.withDensity d) := hSite ▸ inferInstanceAs (IsFiniteMeasure (c • ν₀))
  calc
    μ.withDensity (crossoverCenterWishartFieldDetPower p) = Measure.pi (fun _ : J ↦ μ₀.withDensity d) :=
      (pi_withDensity_eq_withDensity_fin (fun _ : J ↦ μ₀) (fun _ : J ↦ d) (fun _ ↦ hd)).symm
    _ = Measure.pi (fun _ : J ↦ c • ν₀) := by simp only [hSite]
    _ = _ := by
      rw [pi_smul_finite_measures (fun _ : J ↦ ν₀) (fun _ : J ↦ c) (fun _ ↦ hc),Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]

end NHBandPoisson
