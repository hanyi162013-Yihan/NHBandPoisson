module

public import NHBandPoisson.GinibrePolarDeterminantPolynomial
public import NHBandPoisson.CircularGaussianMixedPolynomial
public import NHBandPoisson.GinibreWishartPolarLaw
public import NHBandPoisson.FiniteMeasurePiProduct

/-! The Gaussian factored determinant integral with the two polar arguments redistributed. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ComplexOrder ComplexConjugate BigOperators

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (Fin m) (Fin m) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => J × (F × F) → ℂ

private theorem measurableSet_ginibrePosDef : MeasurableSet {R : M | R.PosDef} := by
  have h : {R : M | R.PosDef} = {R : M | 0 ≤ R} ∩ {R : M | R.det ≠ 0} := by
    ext R
    change R.PosDef ↔ 0 ≤ R ∧ R.det ≠ 0
    exact ⟨fun h ↦ ⟨h.posSemidef.nonneg,
      ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero⟩,fun ⟨hP,hD⟩ ↦
      (Matrix.nonneg_iff_posSemidef.mp hP).posDef_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD))⟩
  rw [h]
  exact (isClosed_le continuous_const continuous_id).measurableSet.inter
    (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl

theorem ae_ginibreScaledWishartLaw_posDef_of_le {r : ℕ}
    (w : ℝ≥0) (hw : 0 < w) (hkr : k ≤ r) :
    ∀ᵐ R ∂ginibreScaledWishartLaw w r k, R.PosDef := by
  rw [ginibreScaledWishartLaw_eq_rowGram w hw]
  apply (ae_map_iff continuous_complexRowGram.measurable.aemeasurable measurableSet_ginibrePosDef).mpr
  have hs : (2*w)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hw.ne')
  filter_upwards [ae_gaussianRowArray_complexRowGram_det_isUnit hs (Fin.castLEEmb hkr)] with Q hQ
  exact (posSemidef_complexRowGram Q).posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hQ)

theorem ae_ginibreScaledWishartLaw_posDef (w : ℝ≥0) (hw : 0 < w) :
    ∀ᵐ R ∂ginibreScaledWishartLaw w k k, R.PosDef :=
  ae_ginibreScaledWishartLaw_posDef_of_le w hw le_rfl

private theorem ginibrePosDef_sqrt (R : M) (hR : R.PosDef) : (CFC.sqrt R).PosDef := by
  let B := CFC.sqrt R
  have hSq : B*B = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hB : IsUnit B.det := by
    have h := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
    rw [← hSq,Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hB)

set_option maxHeartbeats 1800000 in
private theorem integrable_ginibreFactoredGaussian
    (σ : ℝ≥0) (D : A) (z : F → ℂ) (E B : J → A) (w : J → J → ℂ) (n : ℕ) :
    Integrable (fun g : X ↦ ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
      (fun i ↦ Matrix.of (fun a b ↦ g (i,(a,b))))
      (fun i ↦ Matrix.of (fun a b ↦ conj (g (i,(b,a)))))) (Measure.pi (fun _ ↦ circularGaussian σ)) := by
  let e : (J × (F × F)) ≃ (J × (F × F)) := (Equiv.refl J).prodCongr (Equiv.prodComm F F)
  let P := ginibreFactoredDeterminantPolynomial D z E B w n
  have h := integrable_circularGaussianMixedPolynomial (fun _ ↦ σ) e P
  apply h.congr
  refine Filter.Eventually.of_forall fun x ↦ ?_
  let x₁ (i : J) : M := Matrix.of (fun a b ↦ x (i,(a,b)))
  let x₂ (i : J) : M := Matrix.of (fun a b ↦ conj (x (i,(b,a))))
  have hEq : circularGaussianMixedCoordinates e x = ginibrePolarPolynomialValues x₁ x₂ := by
    funext p
    rcases p with ⟨b,i,a,j⟩
    cases b <;> rfl
  change MvPolynomial.eval (circularGaussianMixedCoordinates e x) P = _
  rw [hEq]
  exact eval_ginibreFactoredDeterminantPolynomial D z E B w n x₁ x₂

set_option maxHeartbeats 3900000 in
/-- The factored determinant Gaussian moment as the iterated Wishart–Haar integral
with upper polar arguments (RU) and lower polar arguments (U^*). -/
theorem integral_ginibreFactoredGaussian_eq_redistributed
    (width : ℝ≥0) (hWidth : 0 < width) (D : A) (z : F → ℂ) (E B : J → A)
    (w : J → J → ℂ) (n : ℕ) :
    let σ : ℝ≥0 := (2*width)⁻¹
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw width k k)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ g : X, (ginibreDualityFlavorCovarianceMatrix D z E B g).det *
      ∏ i : J, (ginibreOrdinaryCoordinateMatrix z (fun j ↦ w j i) i g).det^n
       ∂Measure.pi (fun _ ↦ circularGaussian σ)) =
    ∫ R : J → M, ∫ Y : J → U,
      ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
        (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν := by
  intro σ ν μ
  let K (g : X) := ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
      (fun i ↦ Matrix.of (fun a b ↦ g (i,(a,b))))
      (fun i ↦ Matrix.of (fun a b ↦ conj (g (i,(b,a)))))
  let ρ := Measure.pi (fun _ : J × (F × F) ↦ circularGaussian σ)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw width k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (width:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let pack (p : (J → M) × (J → U)) (i : J) := (p.1 i,p.2 i)
  let T (p : (J → M) × (J → U)) := ginibrePolarFlatArray (pack p)
  have hT : MeasurePreserving T (ν.prod μ) ρ :=
    (measurePreserving_ginibrePolarFlatArray width hWidth).comp
      (measurePreserving_pi_prod_assemble (fun _ : J ↦ ginibreScaledWishartLaw width k k)
        (fun _ : J ↦ complexUnitaryHaar F))
  have hK : Integrable K ρ := integrable_ginibreFactoredGaussian σ D z E B w n
  have hMap : (∫ g, K g ∂ρ) = ∫ p, K (T p) ∂ν.prod μ := by
    have hMeas : AEStronglyMeasurable K ((ν.prod μ).map T) := hT.map_eq ▸ hK.aestronglyMeasurable
    rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hMeas]
  have hArgs (p : (J → M) × (J → U)) :
      K (T p) = ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n
        (fun i ↦ CFC.sqrt (p.1 i)*(p.2 i).val)
        (fun i ↦ (p.2 i).valᴴ*CFC.sqrt (p.1 i)) := by
    have hUpper (i : J) :
      (Matrix.of (fun a b ↦ T p (i,(a,b)))) = CFC.sqrt (p.1 i)*(p.2 i).val := rfl
    have hLower (i : J) :
      (Matrix.of (fun a b ↦ conj (T p (i,(b,a))))) = (p.2 i).valᴴ*CFC.sqrt (p.1 i) := by
      change (CFC.sqrt (p.1 i)*(p.2 i).val)ᴴ = _
      have h' : (CFC.sqrt (p.1 i))ᴴ = CFC.sqrt (p.1 i) :=
        (CFC.sqrt_nonneg (p.1 i)).isSelfAdjoint
      rw [Matrix.conjTranspose_mul,h']
    simp only [K,hUpper,hLower]
  have hFull : ∀ᵐ R ∂ν, ∀ i : J, (R i).PosDef := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : J ↦ ginibreScaledWishartLaw width k k) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_posDef width hWidth)
  simp_rw [← ginibreFormalFactoredDeterminant_fromDiagonalArguments D z E B w n]
  change (∫ g, K g ∂ρ) = _
  have hInt : Integrable (fun p ↦ K (T p)) (ν.prod μ) := hT.integrable_comp_of_integrable hK
  rw [hMap,integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [hFull] with R hR
  simp_rw [hArgs]
  have hR' (i : J) : (CFC.sqrt (R i)).PosDef := ginibrePosDef_sqrt _ (hR i)
  have h := integral_ginibreFormalFactoredDeterminant_redistribution D z E B w _ hR' n
  have hSq (i : J) : CFC.sqrt (R i) * CFC.sqrt (R i) = R i :=
    CFC.sqrt_mul_sqrt_self _ (hR i).posSemidef.nonneg
  simpa only [hSq] using h

end NHBandPoisson
