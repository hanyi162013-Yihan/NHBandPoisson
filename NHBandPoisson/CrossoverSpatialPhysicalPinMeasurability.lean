module

public import NHBandPoisson.CrossoverSpatialMicroscopicStrictMass
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable
public import NHBandPoisson.CrossoverSpatialPhysicalComplement

/-! Measurability of the physical pin with a variable frame, so that
Tonelli's theorem applies to the strict and positive-frame variables. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "H" => HermitianMatrixCoordinates (k+1)
local notation "P" => FlagLowerEntry (k+1)
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "A" => Matrix (J × F) F ℂ
local notation "N" => Matrix (J × F) (Fin ((k+1)*l)) ℂ

theorem measurable_crossoverSpatialRegularRadialAngularLIntegral {W : ℕ}
    {S : Type*} [MeasurableSpace S] (f : S → (J → M) → (J → U) → ℝ≥0∞)
    (hf : Measurable (fun p : S × ((J → M) × (J → U)) ↦ f p.1 p.2.1 p.2.2)) (r q : ℝ) :
    Measurable (fun p ↦ crossoverSpatialRegularRadialAngularLIntegral k l W (f p) r q) := by
  let R (y : J → H) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let K := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let E := {Y : J → U | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := (Measure.pi (fun _ : J ↦ complexUnitaryHaar F)).restrict E
  let ν := (volume : Measure (J → H)).restrict K
  let Z := crossoverCompactAngularTangentVolume k l (W-(k+1))
  let b (y : J → H) := ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re))
  have hR : Continuous R := continuous_pi fun i ↦
    (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
  have hb : Measurable b := (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply i).comp hR).matrix_trace).const_mul _)).measurable.ennreal_ofReal
  let read (p : (S × (J → H)) × (J → U)) : S × ((J → M) × (J → U)) :=
    (p.1.1,(R p.1.2,p.2))
  have hRead : Measurable read := (measurable_fst.comp measurable_fst).prodMk
    ((hR.measurable.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hIn : Measurable (fun p : S × (J → H) ↦ ∫⁻ Y, f p.1 (R p.2) Y ∂μ) :=
    (hf.comp hRead).lintegral_prod_right' (ν:=μ)
  have hOut : Measurable (fun p : S × (J → H) ↦ b p.2*((∫⁻ Y, f p.1 (R p.2) Y ∂μ)/Z)) :=
    (hb.comp measurable_snd).mul (hIn.div_const Z)
  exact measurable_const.mul (hOut.lintegral_prod_right' (ν:=ν))

private theorem measurable_matrixProduct {D ι ρ κ : Type*} [MeasurableSpace D] [Fintype ρ]
    {f : D → Matrix ι ρ ℂ} {g : D → Matrix ρ κ ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun p ↦ f p * g p) := by
  change Measurable (fun (p : D) (i : ι) (j : κ) ↦ (f p*g p) i j)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun a _ ↦
    ((measurable_pi_iff.mp (measurable_pi_iff.mp hf i)) a).mul
      ((measurable_pi_iff.mp (measurable_pi_iff.mp hg a)) j)

private theorem measurable_conjFlag {D ι κ : Type*} [MeasurableSpace D]
    [Fintype ι] [Fintype κ] {f : D → Matrix ι κ ℂ} (hf : Measurable f) :
    Measurable (fun p ↦ (f p)ᴴ) :=
  continuous_id.matrix_conjTranspose.measurable.comp hf

private theorem measurable_spatialCovarianceInverse {D : Type*} [MeasurableSpace D]
    {Q : D → A} (hQ : Measurable Q) (i : J) :
    Measurable (fun p ↦ (flagConstraintCovariance (ginibreRingAmplitudeActive i) (Q p))⁻¹) :=
  measurable_complexMatrixInverse.comp
    (measurable_matrixProduct (measurable_matrixProduct (measurable_conjFlag hQ) measurable_const) hQ)

set_option maxHeartbeats 6000000 in
theorem measurable_ginibreRingSpatialSpecialRadialFactor_joint (z : F → ℂ) (a : J → ℂ) (ε : ℝ) :
    Measurable (fun p : (A × N) × ((J → M) × ((J → M) × (J → U))) ↦
      ginibreRingSpatialSpecialRadialFactor z p.2.1 a ε p.1.1 p.1.2 p.2.2.1 p.2.2.2) := by
  let D := (A × N) × ((J → M) × ((J → M) × (J → U)))
  let T (p : D) := p.2.1
  let Q (p : D) := p.1.1
  let V (p : D) := p.1.2
  let R (p : D) := p.2.2.1
  let Y (p : D) := p.2.2.2
  let S (p : D) := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    (Q p) (V p) (V p) (T p) (Matrix.diagonal (fun i : J × F ↦ -(ε:ℂ)*a i.1))
  have hQ : Measurable Q := measurable_fst.comp measurable_fst
  have hV : Measurable V := measurable_snd.comp measurable_fst
  have hT : Measurable T := measurable_fst.comp measurable_snd
  have hR : Measurable R := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hY (i : J) : Measurable (fun p : D ↦ (Y p i).val) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hQstar := measurable_conjFlag hQ
  have hVstar := measurable_conjFlag hV
  have hInv (i : J) := measurable_spatialCovarianceInverse hQ i
  have hS : Measurable S := by
    have hTerm (i : J) : Measurable (fun p : D ↦ ginibreRingAmplitudeBlock i * (Q p * T p i) *
        ((flagConstraintCovariance (ginibreRingAmplitudeActive i) (Q p))⁻¹ * (Q p)ᴴ *
          ginibreRingAmplitudeActive i)) :=
      measurable_matrixProduct (measurable_matrixProduct measurable_const
        (measurable_matrixProduct hQ ((measurable_pi_apply i).comp hT)))
        (measurable_matrixProduct (measurable_matrixProduct (hInv i) hQstar) measurable_const)
    unfold S ginibreSpatialProjectedFlagMean
    exact measurable_matrixProduct (measurable_matrixProduct hVstar
      ((Finset.measurable_sum _ fun i _ ↦ hTerm i).sub_const _)) hV
  have hCov (i : J) : Measurable (fun p : D ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) (Q p) (V p)) := by
    let Λ := ginibreRingAmplitudeActive (k:=k+1) i
    have hTerm := measurable_matrixProduct
      (measurable_matrixProduct (measurable_matrixProduct
        (measurable_matrixProduct (measurable_const (a:=Λ)) hQ) (hInv i)) hQstar)
      (measurable_const (a:=Λ))
    unfold flagComplementCovariance flagRowResidualCovariance
    exact measurable_matrixProduct (measurable_matrixProduct hVstar (hTerm.const_sub Λ)) hV
  have hBlock (i : J) : Measurable (fun p : D ↦ (V p)ᴴ*ginibreRingAmplitudeBlock i*V p) :=
    measurable_matrixProduct (measurable_matrixProduct hVstar measurable_const) hV
  have hRY (i : J) : Measurable (fun p : D ↦ R p i*(Y p i).val) :=
    measurable_matrixProduct ((measurable_pi_apply i).comp hR) (hY i)
  have hYstar (i : J) := measurable_conjFlag (hY i)
  refine continuous_id.matrix_det.measurable.comp ?_
  change Measurable (fun p : D ↦ ginibreFormalSpecialMatrix (RingHom.id ℂ) (S p) z
    (fun i ↦ (V p)ᴴ*ginibreRingAmplitudeBlock i*V p)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) (Q p) (V p))
    (fun i ↦ R p i*(Y p i).val) (fun i ↦ (Y p i).valᴴ))
  apply Measurable.of_eval_matrix
  intro i j
  rcases i with i | i <;> rcases j with j | j
  all_goals simp only [ginibreFormalSpecialMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.of_apply,
    Matrix.blockDiagonal_apply, Matrix.sub_apply, RingHom.id_apply]
  · split_ifs <;> fun_prop
  · exact (Finset.measurable_sum _ fun v _ ↦
      ((measurable_pi_apply j.1).comp ((measurable_pi_apply i.1).comp (hBlock v))).mul
        ((measurable_pi_apply j.2).comp ((measurable_pi_apply i.2).comp (hRY v)))).neg
  · exact Finset.measurable_sum _ fun v _ ↦
      ((measurable_pi_apply j.1).comp ((measurable_pi_apply i.1).comp (hCov v))).mul
        ((measurable_pi_apply j.2).comp ((measurable_pi_apply i.2).comp (hYstar v)))
  · split_ifs <;> fun_prop

theorem measurable_ginibreSpatialMeanCost_frame_source :
    Measurable (fun p : A × (J → M) ↦ ginibreSpatialMeanCost ginibreRingAmplitudeBlock
      ginibreRingAmplitudeActive p.1 p.2) := by
  let D := A × (J → M)
  let Q (p : D) := p.1
  let T (i : J) (p : D) := p.2 i
  let Λ (i : J) (p : D) := (flagConstraintCovariance (ginibreRingAmplitudeActive i) (Q p))⁻¹
  let F₀ (i : J) (p : D) := (Q p)ᴴ * ginibreRingAmplitudeBlock i * Q p
  have hQ : Measurable Q := measurable_fst
  have hQa : Measurable (fun p : D ↦ (Q p)ᴴ) := measurable_conjFlag hQ
  have hT (i : J) : Measurable (T i) := (measurable_pi_apply i).comp measurable_snd
  have hΛ (i : J) : Measurable (Λ i) := measurable_spatialCovarianceInverse hQ i
  have hF₀ (i : J) : Measurable (F₀ i) :=
    measurable_matrixProduct (measurable_matrixProduct hQa measurable_const) hQ
  let f (i : J) (p : D) := (T i p)ᴴ * F₀ i p * T i p * Λ i p
  have hf (i : J) : Measurable (f i) := by
    have hA : Measurable (fun p : D ↦ (T i p)ᴴ * F₀ i p) :=
      measurable_matrixProduct (measurable_conjFlag (hT i)) (hF₀ i)
    have hB : Measurable (fun p : D ↦ (T i p)ᴴ * F₀ i p * T i p) :=
      measurable_matrixProduct hA (hT i)
    exact measurable_matrixProduct hB (hΛ i)
  have hTrace : Measurable (fun B : M ↦ B.trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable
  change Measurable (fun p : D ↦ ∑ i, (f i p).trace.re)
  exact Finset.measurable_fun_sum _ (fun i _ ↦ hTrace.comp (hf i))

set_option maxHeartbeats 6500000 in
theorem measurable_crossoverSpatialPhysicalPinWeight (W : ℕ)
    (v : X → N) (hv : Measurable v) (ξ : F → ℂ) (a : J → ℂ) :
    Measurable (fun p : (X × M) × ((J → M) × (J → U)) ↦
      crossoverSpatialPhysicalPinWeight W p.1.1 (v p.1.1) ξ p.1.2 a p.2.1 p.2.2) := by
  let D := (X × M) × ((J → M) × (J → U))
  let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Q (p : D) := crossoverSpatialPhysicalAmplitudeFrame p.1.1
  let V (p : D) := v p.1.1
  let T (p : D) (i : J) := (ε:ℂ) • (p.1.2-a i • (1:M))
  let z (j : F) := (ε:ℂ)*ξ j
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F × F)
  have hQ : Measurable Q := measurable_crossoverSpatialPhysicalAmplitudeFrame.comp (measurable_fst.comp measurable_fst)
  have hV : Measurable V := hv.comp (measurable_fst.comp measurable_fst)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    let mapStrict (B : M) := (ε:ℂ) • (B-a i • (1:M))
    have hF : Continuous mapStrict := by
      change Continuous (fun B : M ↦ (ε:ℂ) • (B-a i • (1:M)))
      have hSub : Continuous (fun B : M ↦ B-a i • (1:M)) := continuous_id.sub continuous_const
      exact hSub.const_smul (ε:ℂ)
    exact hF.measurable.comp (measurable_snd.comp measurable_fst)
  let read (p : D) : (A × N) × ((J → M) × ((J → M) × (J → U))) := ((Q p,V p),(T p,p.2))
  have hRead : Measurable read := (hQ.prodMk hV).prodMk (hT.prodMk measurable_snd)
  let F₀ (p : (A × N) × ((J → M) × ((J → M) × (J → U)))) :=
    ginibreRingSpatialSpecialRadialFactor z p.2.1 a ε p.1.1 p.1.2 p.2.2.1 p.2.2.2
  have hF₀ : Measurable F₀ := measurable_ginibreRingSpatialSpecialRadialFactor_joint z a ε
  let special (p : D) := (F₀ ∘ read) p/Δ
  have hF : Measurable special := (hF₀.comp hRead).div_const Δ
  let readCost (p : D) : A × (J → M) := (Q p,T p)
  have hReadCost : Measurable readCost := hQ.prodMk hT
  let cost (p : A × (J → M)) :=
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive p.1 p.2
  have hCost : Measurable cost := measurable_ginibreSpatialMeanCost_frame_source (k:=k) (l:=l)
  let C := cost ∘ readCost
  have hC : Measurable C := hCost.comp hReadCost
  let pin (p : D) := (Real.exp (-(W:ℝ)*C p):ℂ)
  have hExp : Measurable pin :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (hC.const_mul (-(W:ℝ))))
  let ordinary (p : D) :=
    ∏ i, ginibreRingOrdinaryRedistributedFactor (fun j ↦ (ε:ℂ)*(ξ j-a i)) p.2.1 p.2.2 i ^ (W-(k+1))
  have hOrd : Measurable ordinary := by
    unfold ordinary
    apply Finset.measurable_fun_prod
    intro i _
    exact ((continuous_ginibreRingOrdinaryRedistributedFactor _ i).measurable.comp measurable_snd).pow_const _
  change Measurable (fun p : D ↦ ordinary p * pin p * special p)
  exact (hOrd.mul hExp).mul hF

theorem measurable_crossoverSpatialPhysicalPinDifferenceMass (W : ℕ) (v : X → N) (hv : Measurable v)
    (ξ : F → ℂ) (a : J → ℂ) (r q : ℝ) :
    Measurable (fun p : X × M ↦ crossoverSpatialPhysicalPinDifferenceMass k l W p.1 (v p.1) ξ p.2 a r q) := by
  simp only [crossoverSpatialPhysicalPinDifferenceMass_eq_regularLIntegral]
  apply measurable_crossoverSpatialRegularRadialAngularLIntegral
  exact ((measurable_crossoverSpatialPhysicalPinWeight W v hv ξ a).sub
    (measurable_crossoverSpatialPhysicalPinWeight W v hv ξ 0)).norm.ennreal_ofReal

end NHBandPoisson
