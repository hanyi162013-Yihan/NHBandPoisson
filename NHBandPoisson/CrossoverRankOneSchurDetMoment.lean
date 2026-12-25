module

public import NHBandPoisson.CrossoverRankOneSchurIntegral
public import NHBandPoisson.CrossoverRankOneSchurMassCoordinates

/-! The rank-one conditional Haar Schur determinant at a
physical frame equals its signed scalar radial and winding integral. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (J → M) × (J → U)
local notation "R" => Fin 1 ⊕ Fin m
local notation "P" => Matrix (J × F) (Fin (1*l)) ℂ
local notation "Q" => Matrix (J × F) F ℂ

private theorem continuous_crossoverRankOneSchurMatrixRadialAngularIntegrand
    (k : ℕ) (z a : ℂ) (V : Q) (U₀ : P) :
    Continuous (fun x : X ↦ ginibreRingRedistributedIntegrand (fun _ : F ↦ z) (a • (1:M))
      V U₀ x.1 x.2 k) := by
  let p := ginibreFactoredDeterminantPolynomial
    (ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V U₀ (a • (1:M)))
    (fun _ : F ↦ z)
    (fun i ↦ U₀ᴴ*ginibreRingAmplitudeBlock i*U₀)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) V U₀) ginibreRingOrdinaryWeight k
  let f (x : X) := ginibrePolarPolynomialValues (fun i ↦ x.1 i*(x.2 i).val) (fun i ↦ (x.2 i).valᴴ)
  have hf : Continuous f := by
    refine continuous_pi fun ⟨s,i,j,r⟩ ↦ ?_
    have hY : Continuous (fun x : X ↦ (x.2 i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    cases s
    · exact (continuous_apply r).comp ((continuous_apply j).comp hY.matrix_conjTranspose)
    · exact (continuous_apply r).comp ((continuous_apply j).comp
        (((continuous_apply i).comp continuous_fst).matrix_mul hY))
  exact ((MvPolynomial.continuous_eval p).comp hf).congr
    (fun x ↦ eval_ginibreFactoredDeterminantPolynomial _ _ _ _ _ _ _ _)

theorem schurFlagUpperOfSpectral_rankOne (a : ℂ) (v : FlagLowerEntry 1 → ℂ) :
    schurFlagUpperOfSpectral (fun _ : F ↦ a) v=a • (1:M) := by
  ext i j
  have h : j=i := Subsingleton.elim _ _
  subst j
  rw [schurFlagUpperOfSpectral_diag]
  simp

set_option maxHeartbeats 2000000 in
theorem integral_crossoverRankOneSchurWishart_eq_expMap
    (k : ℕ) (G : X → ℂ) (hG : Measurable G) :
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ r : J → M, ∫ Y : J → U, G (r,Y) ∂μ ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (k+1:ℝ) 1 1)) =
    ∫ r : J → ℝ, ∫ Y : J → U, G ((fun i ↦ crossoverRankOneScalarMatrix (r i:ℂ)),Y)
      ∂μ ∂Measure.pi (fun _ ↦ expMeasure (k+1:ℝ)) := by
  intro μ
  let W := (k+1:ℝ)
  let ν := Measure.pi (fun _ : J ↦ expMeasure W)
  let νM := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W 1 1)
  let f (r : ℝ) := crossoverRankOneScalarMatrix (r:ℂ)
  let T (r : J → ℝ) := fun i ↦ f (r i)
  have hW : 0<W := by unfold W; positivity
  have hf : Measurable f := (Complex.continuous_ofReal.smul (continuous_const (y:=(1:M)))).measurable
  have hLaw := ginibreScaledWishartLaw_rankOne_eq_expMap hW
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  let : IsProbabilityMeasure (ginibreScaledWishartLaw W 1 1) :=
    hLaw.symm ▸ (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hT : MeasurePreserving T ν νM := by
    exact measurePreserving_pi (fun _ : J ↦ expMeasure W)
      (fun _ : J ↦ ginibreScaledWishartLaw W 1 1) (fun _ ↦ ⟨hf,hLaw.symm⟩)
  have hM : Measurable (fun r : J → M ↦ ∫ Y : J → U, G (r,Y) ∂μ) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  change (∫ r, ∫ Y, G (r,Y) ∂μ ∂νM)=_
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hM.aestronglyMeasurable]

theorem integral_crossoverRankOneSchurWishart_eq_scalar (k : ℕ) (a : ℂ) (V : Q) (U₀ : P) :
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ r : J → M, ∫ Y : J → U, ginibreRingRedistributedIntegrand (fun _ : F ↦ a) (a • (1:M))
      V U₀ r Y k ∂μ ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (k+1:ℝ) 1 1)) =
    ∫ r : J → ℝ, ∫ Y : J → U, crossoverRankOneSchurRadialAngularIntegrand k a V U₀ (r,Y)
      ∂μ ∂Measure.pi (fun _ ↦ expMeasure (k+1:ℝ)) := by
  let : OpensMeasurableSpace X := inferInstanceAs (OpensMeasurableSpace ((J → F → F → ℂ) × (J → U)))
  exact integral_crossoverRankOneSchurWishart_eq_expMap k _
    (continuous_crossoverRankOneSchurMatrixRadialAngularIntegrand k a a V U₀).measurable

set_option maxHeartbeats 2200000 in
/-- The conditional one-line determinant at a test energy has the exact
redistributed integrand with the regression mean at the pin energy. -/
theorem integral_crossoverRankOneMixedSchurDet_eq_redistributed
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    ∃ V : Q, ∃ U₀ : P, ∃ B : J → M,
      (Matrix.fromCols V U₀)ᴴ*Matrix.fromCols V U₀=1 ∧
      (∀ i, (B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
        ∀ a b, V (i,a) b=B i a b) ∧
      ∀ (a z : ℂ),
      let S := schurFlagReindexedRingSupport d
      let Q₀ := schurFlagUnitaryColumns u
      let Vc := schurFlagComplementColumns u
      let W : ℝ≥0 := ((1+k:ℕ):ℝ≥0)
      let A := a • (1:M)
      let Z := fun _ : F ↦ z
      let T (x : SchurFlagSplitRows S q) :=
        Vcᴴ*schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q₀,A) x)*Vc
      (∫ x, ((‖(T x-z • (1:Matrix (Fin m) (Fin m) ℂ)).det‖^2:ℝ):ℂ)
        ∂schurFlagRegressionSampleLaw S q (6*W)⁻¹) =
      ∫ r : J → ℝ, ∫ Y : J → U,
        ginibreRingRedistributedIntegrand Z A V U₀ (fun i ↦ crossoverRankOneScalarMatrix (r i:ℂ)) Y k
          ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F) ∂Measure.pi (fun _ ↦ expMeasure (k+1:ℝ)) := by
  obtain ⟨V,U₀,B,hFrame,hB,hFactors⟩ := det_schurFlagRingGinibreDualityMatrixAt_ordinarySpecial_withFrame d u hMass
  refine ⟨V,U₀,B,hFrame,hB,?_⟩
  intro a z S Q₀ U₁ W A Z T
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V U₀ A
  let E (i : J) := U₀ᴴ*ginibreRingAmplitudeBlock i*U₀
  let B₁ (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) V U₀
  have hWnn : 0<W := by unfold W; positivity
  have hWReal : (W:ℝ)=(k+1:ℝ) := by unfold W; simp [Nat.cast_add,add_comm]
  have hD := coe_integral_schurFlagHaarComplementDet_eq_ginibreDualityAt d q (by omega) u A Z hV
  simp only [Fin.prod_univ_one] at hD
  simp_rw [hFactors,ginibreProjectedFlagDualMatrix] at hD
  rw [hD,integral_ginibreFactoredGaussian_eq_redistributed W hWnn D Z E B₁ ginibreRingOrdinaryWeight k]
  change (∫ r : J → M, ∫ Y : J → U, ginibreRingRedistributedIntegrand Z A V U₀ r Y k
    ∂Measure.pi (fun _ ↦ complexUnitaryHaar F) ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (W:ℝ) 1 1))=_
  rw [hWReal]
  let : OpensMeasurableSpace X := inferInstanceAs (OpensMeasurableSpace ((J → F → F → ℂ) × (J → U)))
  exact integral_crossoverRankOneSchurWishart_eq_expMap k _
    (continuous_crossoverRankOneSchurMatrixRadialAngularIntegrand k z a V U₀).measurable

set_option maxHeartbeats 2600000 in
theorem coe_toReal_crossoverRankOneSchurDetMoment_eq_signedWindings (hL : 3≤l+1)
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    (a : ℂ) (v : FlagLowerEntry 1 → ℂ) :
    let W : ℝ≥0 := ((1+k:ℕ):ℝ≥0)
    let b := crossoverRankOneSchurLogIncrements d u
    ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*W)⁻¹ u (fun _ ↦ a) v).toReal:ℂ)=
      ((2*Real.pi)⁻¹)^l * ∑ j ∈ crossoverRankOneAdmissibleWindings (l+1),
        ∫ z in crossoverRankOneOpenWindingChart j,
          crossoverRankOneSignedRadialIntegral k a b (crossoverRankOneRealWindingArray j z) := by
  intro W b
  have hW : 0<1+k := by omega
  have hWnn : 0<W := by unfold W; exact_mod_cast hW
  have hWReal : (W:ℝ)=(k+1:ℝ) := by unfold W; simp [Nat.cast_add,add_comm]
  obtain ⟨V,U₀,B,hFrame,hB,hFactors⟩ :=
    det_schurFlagRingGinibreDualityMatrix_ordinarySpecial_withFrame d u hMass
  obtain ⟨hU₀,hP⟩ := crossoverRankOneSchurFromCols_grams V U₀ hFrame
  let z : F → ℂ := fun _ ↦ a
  let A := a • (1:M)
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V U₀ A
  let E (i : J) := U₀ᴴ*ginibreRingAmplitudeBlock i*U₀
  let B₁ (i : J) := flagComplementCovariance (ginibreRingAmplitudeActive i) V U₀
  have hD := coe_toReal_schurFlagHaarDetMoment_eq_ginibreDuality d q hW u z v hV
  have hUpper : schurFlagUpperOfSpectral z v=A := schurFlagUpperOfSpectral_rankOne a v
  have hI := integral_ginibreFactoredGaussian_eq_redistributed W hWnn D z E B₁ ginibreRingOrdinaryWeight k
  change ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q (6*W)⁻¹ u z v).toReal:ℂ)=_
  rw [hD]
  simp_rw [hFactors,hUpper,ginibreProjectedFlagDualMatrix]
  rw [hI]
  change (∫ r : J → M, ∫ Y : J → U, ginibreRingRedistributedIntegrand z A V U₀ r Y k
    ∂Measure.pi (fun _ ↦ complexUnitaryHaar F) ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (W:ℝ) 1 1))=_
  rw [hWReal,integral_crossoverRankOneSchurWishart_eq_scalar k a V U₀]
  have hEq := crossoverRankOneSchurAmplitude_eq_heights d u hMass V B hB
  rw [hEq] at hP ⊢
  exact integral_crossoverRankOneSchurRadialAngular_eq_signedWindings hL b
    (sum_logMassIncrements _) U₀ hU₀ hP k a

end NHBandPoisson
