module

public import NHBandPoisson.CrossoverSpatialFullRadialAngularMeasure
public import NHBandPoisson.GinibreComplexRadialExpectation

/-! The radial-angular comparison coordinates carry the square
Wishart and Haar law up to the exact source-free normalization. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])

set_option maxHeartbeats 6100000 in
theorem lintegral_pi_ginibreSquareWishartLaw_eq_radialGaussian (k l W : ℕ) (hW : 0 < W)
    (f : (J[l] → M[k]) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ R, f R ∂Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))) =
      (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) 0)^(l+1) *
        ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
          crossoverSpatialRadialGaussianWeight k l W x*f (crossoverSpatialRadialRead k l x) := by
  classical
  let R := crossoverSpatialRadialRead k l
  let S := crossoverSpatialRadialProductCone (k+1) (l+1)
  let g := crossoverSpatialRadialGaussianWeight k l W
  let w := (W:ℝ)
  have hWr : 0 < w := Nat.cast_pos.mpr hW
  have h := lintegral_pi_shiftedGinibreScaledWishartLaw_eq_density (k+1) 0 (l+1) hWr
    (0:M[k]) Matrix.isHermitian_zero f hf
  have hb : hermitianMatrixReadout (0:M[k]) = 0 := (hermitianMatrixReadoutLinear (k+1)).map_zero
  simp only [hb, add_zero, sub_zero, Measure.map_id'] at h
  rw [h]
  congr 1
  have hS : MeasurableSet S := measurableSet_crossoverSpatialRadialProductCone _ _
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have hSite (i : J[l]) : ginibreScaledWishartWeight w 0 (x i) =
        ENNReal.ofReal (Real.exp (-w*(R x i).trace.re)) := by
      have hPos := posDef_of_mem_crossoverSpatialRadialProductCone hx i
      unfold ginibreScaledWishartWeight
      simp only [ite_eq_left hPos,pow_zero,mul_one]
      rfl
    simp_rw [hSite, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
    change ENNReal.ofReal (Real.exp (∑ i, -w*(R x i).trace.re))*f (R x) = g x*f (R x)
    rw [← Finset.mul_sum]
    rfl
  · rw [indicator_of_notMem hx]
    have hMissing : ∃ i : J[l], x i ∉ ginibreRadialCone (k+1) 0 := by
      by_contra! h
      exact hx fun i _ ↦ h i
    obtain ⟨i,hi⟩ := hMissing
    have hPos : ¬ (R x i).PosDef := by
      intro hPos
      change (hermitianMatrixOfCoordinates (x i)).PosDef at hPos
      exact hi (by simpa only [ginibreRadialCone, Set.mem_ofPred_eq, zero_smul, sub_zero] using hPos)
    have hZero : ginibreScaledWishartWeight w 0 (x i) = 0 := by
      unfold ginibreScaledWishartWeight
      exact ite_eq_right hPos
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hZero,zero_mul]

def crossoverSpatialRadialPolarNormalization (k l W : ℕ) : ℝ≥0∞ :=
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) (W-(k+1)))^(l+1) *
    (crossoverCompactAngularTangentVolume k l (W-(k+1)))⁻¹ *
    ((ginibreScaledWishartDensityConstant (W:ℝ) (k+1) 0)^(l+1))⁻¹

set_option maxHeartbeats 6600000 in
theorem map_crossoverSpatialFullRadialAngularMeasure_eq_WishartHaar (k l W : ℕ) (hW : 0 < W) :
    (crossoverSpatialFullRadialAngularMeasure k l W).map
      (fun p : C[k,l] ↦ (crossoverSpatialRadialRead k l p.1,p.2)) =
      crossoverSpatialRadialPolarNormalization k l W •
        (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))).prod
          (Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])) := by
  let η := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let D := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) (W-(k+1)))^(l+1)
  let D₀ := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) 0)^(l+1)
  let Z := crossoverCompactAngularTangentVolume k l (W-(k+1))
  let T (p : C[k,l]) := (crossoverSpatialRadialRead k l p.1,p.2)
  let g := crossoverSpatialRadialGaussianWeight k l W
  have hD₀ : D₀ ≠ 0 := pow_ne_zero _ (ginibreScaledWishartDensityConstant_ne_zero _
    (Nat.cast_pos.mpr hW) _ _)
  have hD₀' : D₀ ≠ ⊤ := ENNReal.pow_ne_top (ginibreScaledWishartDensityConstant_ne_top _ _ _)
  have hT : Measurable T := ((continuous_crossoverSpatialRadialRead k l).measurable.comp
    measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  let F₀ (R : J[l] → M[k]) := ∫⁻ Y, f (R,Y) ∂μ
  let A (y : J[l] → H[k]) := g y*F₀ (crossoverSpatialRadialRead k l y)
  have hF : Measurable F₀ := hf.lintegral_prod_right'
  have hA : Measurable A := (measurable_crossoverSpatialRadialGaussianWeight k l W).mul
    (hF.comp (continuous_crossoverSpatialRadialRead k l).measurable)
  change (∫⁻ v, f v ∂(crossoverSpatialFullRadialAngularMeasure k l W).map T) =
    ∫⁻ v, f v ∂ (D*Z⁻¹*D₀⁻¹) • η.prod μ
  rw [lintegral_map hf hT, lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hf.aemeasurable]
  change (∫⁻ v, (f ∘ T) v ∂crossoverSpatialFullRadialAngularMeasure k l W) = _
  rw [lintegral_crossoverSpatialFullRadialAngularMeasure k l W _ (hf.comp hT)]
  change D*(∫⁻ y in crossoverSpatialRadialProductCone (k+1) (l+1), g y*(F₀ (crossoverSpatialRadialRead k l y)/Z)) =
    (D*Z⁻¹*D₀⁻¹)*(∫⁻ R, F₀ R ∂η)
  rw [lintegral_pi_ginibreSquareWishartLaw_eq_radialGaussian k l W hW F₀ hF]
  let S := crossoverSpatialRadialProductCone (k+1) (l+1)
  have hTerm (y : J[l] → H[k]) : g y*(F₀ (crossoverSpatialRadialRead k l y)/Z) = Z⁻¹*A y := by
    unfold A
    rw [div_eq_mul_inv, mul_comm _ Z⁻¹, mul_left_comm]
  simp_rw [hTerm]
  rw [lintegral_const_mul _ hA, mul_assoc (D*Z⁻¹) D₀⁻¹,← mul_assoc D₀⁻¹ D₀,
    ENNReal.inv_mul_cancel hD₀ hD₀', one_mul, mul_assoc]

end NHBandPoisson
