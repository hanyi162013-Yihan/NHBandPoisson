module

public import NHBandPoisson.GinibreConeSimplexCongruence

/-! The invariant positive-field integral agrees in fixed-sum and anchored coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin n → X)
local notation "F" => (Fin (n+1) → M)
local notation "S" => (Fin (n+1) → X)

theorem lintegral_complexWishartConeWeight_eq_inv (k p : ℕ) :
    (∫⁻ x : HermitianMatrixCoordinates k, complexWishartConeWeight (k+p)
      (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) = (complexWishartDensityConstant k p)⁻¹ := by
  let C := complexWishartDensityConstant k p
  let f (x : HermitianMatrixCoordinates k) := complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)
  have h := congrArg (fun μ : Measure (HermitianMatrixCoordinates k) ↦ μ Set.univ)
    (complexWishartLaw_map_hermitianReadout_eq_coneDensity k p)
  rw [Measure.map_apply (continuous_hermitianMatrixReadout k).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_const_mul' _ _ (complexWishartDensityConstant_ne_top k p)] at h
  change 1=C*∫⁻ x, f x ∂hermitianConeMeasure k at h
  have he := congrArg (fun t : ℝ≥0∞ ↦ C⁻¹*t) h.symm
  have hC : C⁻¹*C=1 := ENNReal.inv_mul_cancel (complexWishartDensityConstant_ne_zero k p)
    (complexWishartDensityConstant_ne_top k p)
  change C⁻¹*(C*(∫⁻ x, f x ∂hermitianConeMeasure k))=C⁻¹*1 at he
  rwa [← mul_assoc,hC,one_mul,mul_one] at he

theorem lintegral_ginibreConeSimplex_disintegration_of_normalized_congruence (N : ℕ) {G : F → ℝ≥0∞} (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      (∑ i,A i)=1 → G (fun i ↦ T*A i*Tᴴ)=G A) :
    (∫⁻ x : S, complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (x i)) *
      G (fun i ↦ hermitianMatrixOfCoordinates (x i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) =
      (∫⁻ s : X, complexWishartConeWeight N (hermitianMatrixOfCoordinates s) ∂hermitianConeMeasure k) *
        ginibreConeSimplexPartition G := by
  let C (s : X) := complexWishartConeWeight N (hermitianMatrixOfCoordinates s)
  let W (s : X) := hermitianConeWeight s
  let Z := ginibreConeSimplexPartition G
  have hC : Measurable C := (measurable_complexWishartConeWeight k N).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable
  have hW : Measurable W := measurable_hermitianConeWeight k
  rw [lintegral_ginibreConeTuple_sum N hG]
  simp_rw [lintegral_ginibreConeSimplex_at_sum_of_normalized_congruence _ hG hCong]
  change (∫⁻ s : X, C s*(W s*Z))=(∫⁻ s, C s ∂hermitianConeMeasure k)*Z
  have h (s : X) : C s*(W s*Z)=(W s*C s)*Z := by ac_rfl
  simp_rw [h]
  have hWC : Measurable (fun s : X ↦ W s*C s) := hW.mul hC
  rw [lintegral_mul_const _ hWC,hermitianConeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hW hC]
  rfl

theorem lintegral_ginibreConeSimplex_disintegration (N : ℕ) {G : F → ℝ≥0∞} (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A) :
    (∫⁻ x : S, complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (x i)) *
      G (fun i ↦ hermitianMatrixOfCoordinates (x i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) =
      (∫⁻ s : X, complexWishartConeWeight N (hermitianMatrixOfCoordinates s) ∂hermitianConeMeasure k) *
        ginibreConeSimplexPartition G :=
  lintegral_ginibreConeSimplex_disintegration_of_normalized_congruence N hG
    (fun T hT A hA _ ↦ hCong T hT A hA)

theorem ginibreConeSimplexPartition_eq_anchor {G : F → ℝ≥0∞} (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A) :
    ginibreConeSimplexPartition G =
      ∫⁻ y : V, G (anchoredConeField y) ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k) := by
  have h := (lintegral_ginibreConeSimplex_disintegration (n:=n) k hG hCong).symm.trans
    (lintegral_hermitianConeField_anchor k n G hG hCong)
  let C := complexWishartDensityConstant k 0
  have hI : (∫⁻ x : X, complexWishartConeWeight k (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k)=C⁻¹ := by
    simpa only [Nat.add_zero] using lintegral_complexWishartConeWeight_eq_inv k 0
  rw [hI] at h
  let z : ℝ≥0∞ := ∫⁻ y : V, G (anchoredConeField y) ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)
  have he := congrArg (fun t : ℝ≥0∞ ↦ C*t) h
  change C*(C⁻¹*ginibreConeSimplexPartition G)=C*(C⁻¹*z) at he
  have hC : C*C⁻¹=1 := ENNReal.mul_inv_cancel (complexWishartDensityConstant_ne_zero k 0)
    (complexWishartDensityConstant_ne_top k 0)
  rw [← mul_assoc,hC,one_mul,← mul_assoc,hC,one_mul] at he
  exact he

end NHBandPoisson
