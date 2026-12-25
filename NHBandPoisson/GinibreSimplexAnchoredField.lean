module

public import NHBandPoisson.GinibreNormalizedConeCongruence
public import NHBandPoisson.GinibreSimplexSignedFrameIntegral

/-! The simplex and anchored cones give the same law of the
sum-normalized Gram field, with all frame orientations retained. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => HermitianMatrixCoordinates k
local notation "V" => (Fin l→X)

private def unitaryConeField (u : U) (A : J→M) : J→M := fun i ↦ u.val*A i*u.valᴴ

private theorem measurable_unitaryConeField :
    Measurable (fun p : U×(J→M) ↦ unitaryConeField p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hU : Measurable (fun p : U×(J→M) ↦ p.1.val) := measurable_subtype_coe.comp measurable_fst
  have hA : Measurable (fun p : U×(J→M) ↦ p.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact ginibreMeasurable_matrix_mul (ginibreMeasurable_matrix_mul hU hA)
    (continuous_id.matrix_conjTranspose.measurable.comp hU)

private theorem schurFlagConeActionWeight_unitary (W : ℕ) (u : U) (A : J→M) :
    schurFlagConeActionWeight W (unitaryConeField u A)=schurFlagConeActionWeight W A := by
  have hAvg (i : J) :
      frameMassThreePointAverage (finRotate (l+1)) (unitaryConeField u A) i=
        u.val*frameMassThreePointAverage (finRotate (l+1)) A i*u.valᴴ := by
    simp only [unitaryConeField,frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul]
  simp only [schurFlagConeActionWeight,frameMassAction,hAvg,unitaryConeField,det_unitary_congruence]

private def unitaryConeCoordinates (u : U) (y : V) : V := fun i ↦ hermitianMatrixCongruence u.val (y i)

private theorem measurePreserving_unitaryConeCoordinates (u : U) :
    MeasurePreserving (unitaryConeCoordinates (l:=l) u) (volume : Measure V) volume := by
  have hν : ∀ _ : Fin l,SigmaFinite (volume : Measure X) := fun _ ↦ inferInstance
  exact measurePreserving_pi (fun _ : Fin l ↦ (volume : Measure X)) (fun _ ↦ volume)
    (hν:=hν) fun _ ↦
    ⟨(hermitianMatrixCongruence u.val).toContinuousLinearMap.continuous.measurable,
      volume_map_hermitianMatrixCongruence_unitary u⟩

private theorem measurePreserving_unitaryAnchoredConeCoordinates (u : U) :
    MeasurePreserving (unitaryConeCoordinates (l:=l) u)
      (Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k))
      (Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k)) :=
  measurePreserving_pi _ _ fun _ ↦
    ⟨(hermitianMatrixCongruence u.val).toContinuousLinearMap.continuous.measurable,
      map_hermitianConeMeasure_congruence_unitary u⟩

private theorem ginibreConeSumSlice_unitary (u : U) (y : V) :
    ginibreConeSumSlice (hermitianMatrixReadout (1:M)) (unitaryConeCoordinates u y)=
      fun i ↦ hermitianMatrixCongruence u.val (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y i) := by
  let C := hermitianMatrixCongruence u.val
  let I₀ := hermitianMatrixReadout (1:M)
  have hI : C I₀=I₀ := by
    unfold C I₀ hermitianMatrixCongruence
    change hermitianMatrixReadout (u.val*hermitianMatrixOfCoordinates (hermitianMatrixReadout (1:M))*u.valᴴ)=_
    rw [hermitianMatrixOfCoordinates_readout _ isHermitian_one,Matrix.mul_one,
      complexUnitary_mul_conjTranspose]
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  change I₀-(∑ j,C (y j))=C (I₀-∑ j,y j)
  rw [map_sub,_root_.map_sum,hI]

private theorem ginibreSchurSimplexField_unitary (u : U) (y : V) :
    ginibreSchurSimplexField (unitaryConeCoordinates u y)=unitaryConeField u (ginibreSchurSimplexField y) := by
  funext i
  unfold ginibreSchurSimplexField unitaryConeField
  rw [ginibreConeSumSlice_unitary,hermitianMatrixOfCoordinates_congruence]

private theorem ginibreSchurSimplexDensity_unitary (W : ℕ) (u : U) (y : V) :
    ginibreSchurSimplexDensity W (unitaryConeCoordinates u y)=ginibreSchurSimplexDensity W y := by
  unfold ginibreSchurSimplexDensity ginibreConeTupleDensity
  rw [ginibreConeSumSlice_unitary]
  simp only [hermitianConeWeight_congruence_unitary,hermitianMatrixOfCoordinates_congruence]
  exact congrArg (_*·) (schurFlagConeActionWeight_unitary W u (ginibreSchurSimplexField y))

private theorem anchoredConeField_unitary (u : U) (y : V) :
    anchoredConeField (unitaryConeCoordinates u y)=unitaryConeField u (anchoredConeField y) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (1:M)=u.val*1*u.valᴴ
    rw [Matrix.mul_one,complexUnitary_mul_conjTranspose]
  · exact hermitianMatrixOfCoordinates_congruence _ _

theorem measurable_anchoredSchurConeField :
    Measurable (anchoredConeField (k:=k) (n:=l)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact measurable_const
  · exact (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply j)

private def ginibreUnitaryAveragedGramTest (g : (J→M)→ℝ≥0∞) (A : J→M) : ℝ≥0∞ :=
  ∫⁻ u, g (unitaryConeField u A) ∂complexUnitaryHaar F

private theorem measurable_ginibreUnitaryAveragedGramTest
    {g : (J→M)→ℝ≥0∞} (hg : Measurable g) : Measurable (ginibreUnitaryAveragedGramTest g) :=
  (hg.comp (measurable_unitaryConeField.comp measurable_swap)).lintegral_prod_right'

set_option maxHeartbeats 1100000 in
private theorem ginibreUnitaryAveragedGramTest_unitary {g : (J→M)→ℝ≥0∞} (hg : Measurable g)
    (u : U) (A : J→M) :
    ginibreUnitaryAveragedGramTest g (unitaryConeField u A)=ginibreUnitaryAveragedGramTest g A := by
  have hProd (v : U) : unitaryConeField v (unitaryConeField u A)=unitaryConeField (v*u) A := by
    funext i
    change v.val*(u.val*A i*u.valᴴ)*v.valᴴ=(v.val*u.val)*A i*(v.val*u.val)ᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold ginibreUnitaryAveragedGramTest
  simp_rw [hProd]
  have hPair : Measurable (fun v : U ↦ (v,A)) := measurable_id.prodMk measurable_const
  have hgU : Measurable (fun v : U ↦ g (unitaryConeField v A)) :=
    hg.comp ((measurable_unitaryConeField (k:=k) (l:=l)).comp hPair)
  exact (measurePreserving_mul_right (complexUnitaryHaar F) u).lintegral_comp hgU

set_option maxHeartbeats 4000000 in
theorem lintegral_ginibreSchurSimplex_eq_anchored_normalized
    (W : ℕ) (g : (J→M)→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y : V,ginibreSchurSimplexDensity W y*g (ginibreSchurSimplexField y)) =
      ∫⁻ y : V,schurFlagConeActionWeight W (anchoredConeField y)*
        g (ginibreNormalizeSchurMassField (anchoredConeField y))
          ∂Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k) := by
  let G := ginibreUnitaryAveragedGramTest g
  let N := ginibreNormalizeSchurMassField (k:=k) (l:=l)
  let S := ginibreSchurSimplexField (k:=k) (l:=l)
  let w := ginibreSchurSimplexDensity (k:=k) (l:=l) W
  let A := anchoredConeField (k:=k) (n:=l)
  let c := schurFlagConeActionWeight (k:=k) (L:=l+1) W
  let ν := Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure k)
  have : SigmaFinite (volume : Measure V) := by
    change SigmaFinite (Measure.pi (fun _ : Fin l ↦ (volume : Measure X)))
    exact @Measure.pi.sigmaFinite (Fin l) (fun _ ↦ X) inferInstance
      (fun _ ↦ inferInstance) _ (fun _ ↦ inferInstance)
  have hH : Measurable (fun B : J→M ↦ c B*G (N B)) :=
    (measurable_schurFlagConeActionWeight W).mul
      ((measurable_ginibreUnitaryAveragedGramTest hg).comp measurable_ginibreNormalizeSchurMassField)
  have hCong (T : M) (hT : T.PosDef) (B : J→M) (hB : ∀ i,(B i).PosDef) :
      c (fun i ↦ T*B i*Tᴴ)*G (N (fun i ↦ T*B i*Tᴴ))=c B*G (N B) := by
    have hSum : (∑ i,B i).PosDef :=
      Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hB i)
    obtain ⟨u,hu⟩ := ginibreNormalizeSchurMassField_congruence_exists_unitary B T hT.isUnit hSum
    rw [show c (fun i ↦ T*B i*Tᴴ)=c B from schurFlagConeActionWeight_congruence hT W B hB]
    unfold N G
    rw [hu]
    exact congrArg (c B * ·) (ginibreUnitaryAveragedGramTest_unitary hg u (N B))
  have hAnchor := ginibreConeSimplexPartition_eq_anchor hH hCong
  have hSimplexSum (y : V) : (∑ i,S y i)=1 := by
    change (∑ i,hermitianMatrixOfCoordinatesLinear k
        (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y i))=1
    rw [← _root_.map_sum,sum_ginibreConeSumSlice]
    exact hermitianMatrixOfCoordinates_readout _ isHermitian_one
  have hLeft : ginibreConeSimplexPartition (fun B : J→M ↦ c B*G (N B))=
      ∫⁻ y : V,w y*G (S y) := by
    unfold ginibreConeSimplexPartition ginibreConeTupleDensity
    apply lintegral_congr
    intro y
    change _*(c (S y)*G (N (S y)))=(_*c (S y))*G (S y)
    rw [show N (S y)=S y from ginibreNormalizeSchurMassField_of_sum_eq_one _ (hSimplexSum y),mul_assoc]
  have hSimplex_invariant (u : U) :
      (∫⁻ y : V,w y*g (unitaryConeField u (S y)))=∫⁻ y : V,w y*g (S y) := by
    have hF : Measurable (fun y : V ↦ w y*g (S y)) :=
      (measurable_ginibreSchurSimplexDensity W).mul (hg.comp measurable_ginibreSchurSimplexField)
    refine (lintegral_congr fun y ↦ ?_).trans
      ((measurePreserving_unitaryConeCoordinates u).lintegral_comp hF)
    unfold w S
    rw [ginibreSchurSimplexField_unitary,ginibreSchurSimplexDensity_unitary]
  have hAnchored_invariant (u : U) :
      (∫⁻ y : V,c (A y)*g (unitaryConeField u (N (A y))) ∂ν)=
        ∫⁻ y : V,c (A y)*g (N (A y)) ∂ν := by
    have hF : Measurable (fun y : V ↦ c (A y)*g (N (A y))) :=
      ((measurable_schurFlagConeActionWeight W).comp measurable_anchoredSchurConeField).mul
        ((hg.comp measurable_ginibreNormalizeSchurMassField).comp measurable_anchoredSchurConeField)
    refine (lintegral_congr_ae ?_).trans ((measurePreserving_unitaryAnchoredConeCoordinates u).lintegral_comp hF)
    filter_upwards [ae_hermitianConeMeasure_pi_posDef l k] with y hy
    have hPos (i : J) : (A y i).PosDef := by
      refine Fin.cases ?_ (fun j ↦ hy j) i
      exact Matrix.PosDef.one
    have hSum : (∑ i,A y i).PosDef :=
      Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hPos i)
    rw [show A (unitaryConeCoordinates u y)=unitaryConeField u (A y) from anchoredConeField_unitary u y,
      show c (unitaryConeField u (A y))=c (A y) from schurFlagConeActionWeight_unitary W u (A y)]
    have h := ginibreNormalizeSchurMassField_unitary_congruence (A y) u hSum
    exact congrArg (fun B : J→M ↦ c (A y)*g B) h.symm
  have hAverage {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [SFinite ρ]
      (a : Y→ℝ≥0∞) (B : Y→(J→M)) (ha : Measurable a) (hB : Measurable B)
      (hInv : ∀ u : U,(∫⁻ y,a y*g (unitaryConeField u (B y)) ∂ρ)=∫⁻ y,a y*g (B y) ∂ρ) :
      (∫⁻ y,a y*G (B y) ∂ρ)=∫⁻ y,a y*g (B y) ∂ρ := by
    have hJoint : Measurable (fun p : Y×U ↦ a p.1*g (unitaryConeField p.2 (B p.1))) :=
      (ha.comp measurable_fst).mul
        (hg.comp (measurable_unitaryConeField.comp
          (measurable_snd.prodMk (hB.comp measurable_fst))))
    have hSlices (y : Y) : Measurable (fun u : U ↦ g (unitaryConeField u (B y))) :=
      hg.comp (measurable_unitaryConeField.comp (measurable_id.prodMk measurable_const))
    unfold G ginibreUnitaryAveragedGramTest
    simp_rw [← lintegral_const_mul _ (hSlices _)]
    rw [lintegral_lintegral_swap hJoint.aemeasurable]
    simp_rw [hInv]
    rw [lintegral_const,measure_univ,mul_one]
  calc
    _ = ∫⁻ y : V,w y*G (S y) :=
      (hAverage (volume : Measure V) w S (measurable_ginibreSchurSimplexDensity W)
        measurable_ginibreSchurSimplexField hSimplex_invariant).symm
    _ = ∫⁻ y : V,c (A y)*G (N (A y)) ∂ν := hLeft.symm.trans hAnchor
    _ = _ := hAverage ν (fun y ↦ c (A y)) (fun y ↦ N (A y))
      ((measurable_schurFlagConeActionWeight W).comp measurable_anchoredSchurConeField)
      (measurable_ginibreNormalizeSchurMassField.comp measurable_anchoredSchurConeField) hAnchored_invariant

end NHBandPoisson
