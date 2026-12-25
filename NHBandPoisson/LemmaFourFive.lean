module

public import NHBandPoisson.InvariantJacobianRegularity
public import NHBandPoisson.OriginInverseOverlap
public import NHBandPoisson.InverseOverlapMarkedRegression
public import NHBandPoisson.PinnedLineChart
public import NHBandPoisson.PinnedSpectralCoordinate
public import NHBandPoisson.PinnedMarkRegressionIdentity

/-! Lemma 4.5: the conditional inverse-overlap mark at a right mass profile. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem charpolyCoeff_mul_inverseOverlapByAdjugate_eq (S : BandMatrix W ℓ)
    (hS : S.charpoly.coeff 1≠0) :
    ‖S.charpoly.coeff 1‖^2*inverseOverlapByAdjugate S=inverseOverlapAdjugateNumerator S := by
  have h : ‖S.charpoly.coeff 1‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hS)
  unfold inverseOverlapByAdjugate
  rw [← mul_div_assoc,mul_comm (‖S.charpoly.coeff 1‖^2),mul_div_cancel_right₀ _ h]

theorem conditionalInverseOverlapMean_eq_numerator_div (hW : 0<W) (hℓ : 3≤ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (v : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) :
    conditionalInverseOverlapMean z v=
      expectedInverseOverlapAdjugateNumerator z v/expectedInvariantJacobian z v := by
  unfold conditionalInverseOverlapMean expectedInverseOverlapAdjugateNumerator
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_regressedShift_charpoly_coeff_one_ne_zero hW hℓ z hz v hv] with A hA
  exact congrArg ENNReal.ofReal (charpolyCoeff_mul_inverseOverlapByAdjugate_eq _ hA)

/-- The normalized mark has mean one at the origin on every positive profile. -/
theorem conditionalInverseOverlapMean_zero (hW : 0<W) (hℓ : 3≤ℓ)
    (v : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) :
    conditionalInverseOverlapMean 0 v=1 := by
  have hz : ‖(0:ℂ)‖≤1 := by simp
  have h := expectedInvariantJacobian_pos_ne_top hW hℓ 0 hz v hv
  rw [conditionalInverseOverlapMean_eq_numerator_div hW hℓ 0 hz v hv,
    expectedInverseOverlapAdjugateNumerator_zero hW (by omega) v hv,ENNReal.div_self h.1.ne' h.2]

theorem conditionalInverseOverlapMean_smul (z : ℂ) {c : ℂ} (hc : c≠0) (v : BandVector W ℓ) :
    conditionalInverseOverlapMean z (c • v)=conditionalInverseOverlapMean z v := by
  unfold conditionalInverseOverlapMean
  simp only [smul_comm z c v,matrixRegression_smul hc,expectedInvariantJacobian_smul z hc]

theorem conditionalInverseOverlapMean_eq_of_blockMass (hW : 0<W) (hℓ : 3≤ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (v w : BandVector W ℓ) (hv : ∀ b,0<blockMass v b) (heq : blockMass v=blockMass w) :
    conditionalInverseOverlapMean z v=conditionalInverseOverlapMean z w := by
  let a : Fin W := ⟨0,hW⟩
  have hw : ∀ b,0<blockMass w b := by rw [← heq]; exact hv
  have hN (u : BandVector W ℓ) :
      expectedInverseOverlapAdjugateNumerator z u=
        expectedInverseOverlapAdjugateNumerator z (alignedVector a (blockMass u)) := by
    obtain ⟨V,hV,hV',hAlign⟩ := exists_diagonalBlock_mulVec_eq_aligned a u
    rw [← hAlign,expectedInverseOverlapAdjugateNumerator_diagonalBlock_mulVec z V hV hV']
  rw [conditionalInverseOverlapMean_eq_numerator_div hW hℓ z hz v hv,
    conditionalInverseOverlapMean_eq_numerator_div hW hℓ z hz w hw,
    hN v,hN w,expectedInvariantJacobian_eq_aligned z a v,expectedInvariantJacobian_eq_aligned z a w,heq]

set_option maxHeartbeats 700000 in
theorem conditionalInverseOverlapMean_eq_of_normalizedBlockMass (hW : 0<W) (hℓ : 3≤ℓ)
    (z : ℂ) (hz : ‖z‖≤1) (v w : BandVector W ℓ)
    (hv : ∀ b,0<blockMass v b) (hw : ∀ b,0<blockMass w b)
    (heq : ∀ b,blockMass v b/totalMass v=blockMass w b/totalMass w) :
    conditionalInverseOverlapMean z v=conditionalInverseOverlapMean z w := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,ℓ=n+1 := ⟨ℓ-1,by omega⟩
  have hne (u : BandVector W (n+1)) (hu : ∀ b,0<blockMass u b) : u≠0 := by
    intro h
    have h' := hu 0
    simp [h,blockMass] at h'
  have hScale (u : BandVector W (n+1)) (hu : u≠0) :
      conditionalInverseOverlapMean z (unitLineRepresentative u)=conditionalInverseOverlapMean z u :=
    conditionalInverseOverlapMean_smul z
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos_of_pos (totalMass_pos hu)).ne')) u
  rw [← hScale v (hne v hv),← hScale w (hne w hw)]
  apply conditionalInverseOverlapMean_eq_of_blockMass hW hℓ z hz
  · intro b
    rw [blockMass_unitLineRepresentative (hne v hv)]
    exact div_pos (hv b) (totalMass_pos (hne v hv))
  · funext b
    simp only [blockMass_unitLineRepresentative (hne v hv),blockMass_unitLineRepresentative (hne w hw),heq]

private theorem measurable_regressionShift_rows :
    Measurable (fun p : (ℂ × BandVector W ℓ) × BandRows W ℓ ↦
      conditionedMatrix p.1.2 (p.1.1 • p.1.2) p.2-p.1.1 • 1) := by
  have hz : Measurable (fun p : (ℂ × BandVector W ℓ) × BandRows W ℓ ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hv : Measurable (fun p : (ℂ × BandVector W ℓ) × BandRows W ℓ ↦ p.1.2) :=
    measurable_snd.comp measurable_fst
  have hM := measurable_conditionedMatrix_joint.comp ((hv.prodMk (hz.smul hv)).prodMk measurable_snd)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).sub
    (hz.mul_const ((1 : BandMatrix W ℓ) i j))

theorem measurable_conditionalInverseOverlapMean :
    Measurable (fun p : ℂ × BandVector W ℓ ↦ conditionalInverseOverlapMean p.1 p.2) := by
  let S (p : (ℂ × BandVector W ℓ) × BandRows W ℓ) :=
    conditionedMatrix p.1.2 (p.1.1 • p.1.2) p.2-p.1.1 • 1
  let Q (B : BandMatrix W ℓ) := ‖B.charpoly.coeff 1‖^2
  have hQ : Measurable Q := ((continuous_charpoly_coeff 1).norm.pow 2).measurable
  have hS : Measurable S := measurable_regressionShift_rows
  let N (p : ℂ × BandVector W ℓ) :=
    ∫⁻ y, ENNReal.ofReal (Q (S (p,y))*inverseOverlapByAdjugate (S (p,y))) ∂rowsLaw W ℓ
  let D (p : ℂ × BandVector W ℓ) := ∫⁻ y, ENNReal.ofReal (Q (S (p,y))) ∂rowsLaw W ℓ
  have hN : Measurable N :=
    ((ENNReal.measurable_ofReal.comp (hQ.mul measurable_inverseOverlapByAdjugate)).comp hS).lintegral_prod_right'
  have hD : Measurable D :=
    ((ENNReal.measurable_ofReal.comp hQ).comp hS).lintegral_prod_right'
  have hEq : (fun p : ℂ × BandVector W ℓ ↦ conditionalInverseOverlapMean p.1 p.2)=fun p ↦ N p/D p := by
    funext p
    unfold conditionalInverseOverlapMean expectedInvariantJacobian N D
    let T (A : BandMatrix W ℓ) := matrixRegression p.2 (p.1 • p.2) A-p.1 • 1
    have hT : Measurable T := ((continuous_matrixRegression _ _).sub continuous_const).measurable
    have hN₀ : Measurable (fun A ↦ ENNReal.ofReal (Q (T A)*inverseOverlapByAdjugate (T A))) :=
      ENNReal.measurable_ofReal.comp ((hQ.comp hT).mul (measurable_inverseOverlapByAdjugate.comp hT))
    have hD₀ : Measurable (fun A ↦ ENNReal.ofReal (Q (T A))) :=
      ENNReal.measurable_ofReal.comp (hQ.comp hT)
    change (∫⁻ A,ENNReal.ofReal (Q (T A)*inverseOverlapByAdjugate (T A)) ∂matrixLaw W ℓ) /
      (∫⁻ A,ENNReal.ofReal (Q (T A)) ∂matrixLaw W ℓ)=_
    rw [← rowsLaw_map_matrixFromRows,lintegral_map hN₀ (measurable_matrixFromRows W ℓ),
      lintegral_map hD₀ (measurable_matrixFromRows W ℓ)]
    simp only [T,S,matrixRegression_matrixFromRows]
  rw [hEq]
  exact hN.div hD

set_option maxHeartbeats 1200000 in
/-- Disintegrate the actual inverse-overlap marked intensity through the
right eigenline chart, for arbitrary nonnegative bulk tests of the line. -/
theorem lintegral_inverseOverlapMark_eq_conditionalMean_firstSite
    (hW : 0<W) (hℓ : 4≤ℓ) (hℓ₀ : 0<ℓ)
    {F : BandVector W ℓ → ℝ≥0∞} (hF : Measurable F)
    (hSupp : let i := firstBandSite hW hℓ₀
      ∀ x,1<‖x i‖ → F x=0) :
    let i := firstBandSite hW hℓ₀
    (∫⁻ A,∑ j : Fin (Fintype.card (Site W ℓ)),
      inverseOverlapMark (orderedEigenvalues A j,A)*
        F (pinnedCoordinates i (indexedRightEigenpair j A)) ∂matrixLaw W ℓ)=
      ∫⁻ p : EigenpairMark W ℓ, conditionalInverseOverlapMean p.1
        (pinnedVector i (pinnedCoordinates i p))*F (pinnedCoordinates i p)
      ∂rightEigenpairCountingMeasure W ℓ := by
  intro i
  let G (z : ℂ) (A : BandMatrix W ℓ) := inverseOverlapAdjugateNumerator (A-z • 1)
  let H (x : BandVector W ℓ) := conditionalInverseOverlapMean (x i) (pinnedVector i x)*F x
  have hH : Measurable H := (measurable_conditionalInverseOverlapMean.comp
    ((measurable_pi_apply i).prodMk (continuous_pinnedVector i).measurable)).mul hF
  have hEq (A : BandMatrix W ℓ) (x : BandVector W ℓ)
      (hEig : A *ᵥ pinnedVector i x=x i • pinnedVector i x)
      (hJ : (pinnedResidualJacobianMatrix A i x).det≠0) :
      ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*inverseOverlapMark (x i,A)=
        ENNReal.ofReal (G (x i) A) := by
    have hN := norm_det_pinnedResidualJacobian_eq_charpoly_coeff A i x hEig
    have h : (A-x i • 1).charpoly.coeff 1≠0 :=
      norm_ne_zero_iff.mp (hN ▸ norm_ne_zero_iff.mpr hJ)
    rw [hN,inverseOverlapMark]
    change _*ENNReal.ofReal (inverseOverlapByAdjugate (A-x i • 1))=_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),charpolyCoeff_mul_inverseOverlapByAdjugate_eq _ h]
  rw [lintegral_matrixMarkedPinned_eq_regression_firstSite hW hℓ hℓ₀
    measurable_inverseOverlapMark G
    (fun z ↦ continuous_inverseOverlapAdjugateNumerator.comp (continuous_id.sub continuous_const))
    (fun _ _ ↦ inverseOverlapAdjugateNumerator_nonneg _) hEq hF]
  have hTest (p : EigenpairMark W ℓ) :
      conditionalInverseOverlapMean p.1 (pinnedVector i (pinnedCoordinates i p))*
        F (pinnedCoordinates i p)=H (pinnedCoordinates i p) := by
    unfold H
    rw [pinnedCoordinates_at_pin]
  simp_rw [hTest]
  rw [lintegral_countingMeasure_pinnedCoordinates_kacRice hW hℓ i hH]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_pinnedDomain i)] with x hx
  let v := pinnedVector i x
  let z := x i
  let d := rowActionDensity v (z • v)
  have hN : (∫⁻ y,ENNReal.ofReal (G z (conditionedMatrix v (z • v) y)) ∂rowsLaw W ℓ)=
      expectedInverseOverlapAdjugateNumerator z v := lintegral_inverseOverlapAdjugateNumerator_conditioned z v
  change d*(∫⁻ y,ENNReal.ofReal (G z (conditionedMatrix v (z • v) y)) ∂rowsLaw W ℓ)*F x=
    d*expectedPinnedSquaredJacobian i x*(conditionalInverseOverlapMean z v*F x)
  by_cases hz : ‖z‖≤1
  · have hv : ∀ b,0<blockMass v b := blockMass_pos_of_coords_ne_zero hW v hx
    have h := expectedInvariantJacobian_pos_ne_top hW (by omega) z hz v hv
    rw [hN,expectedPinnedSquaredJacobian_eq_invariant i hx,
      conditionalInverseOverlapMean_eq_numerator_div hW (by omega) z hz v hv]
    have hCancel : expectedInvariantJacobian z v*
        (expectedInverseOverlapAdjugateNumerator z v/expectedInvariantJacobian z v)=
        expectedInverseOverlapAdjugateNumerator z v := by
      rw [div_eq_mul_inv,mul_comm (expectedInverseOverlapAdjugateNumerator z v),← mul_assoc,
        ENNReal.mul_inv_cancel h.1.ne' h.2,one_mul]
    change d*expectedInverseOverlapAdjugateNumerator z v*F x=
      d*expectedInvariantJacobian z v*
        ((expectedInverseOverlapAdjugateNumerator z v/expectedInvariantJacobian z v)*F x)
    rw [mul_assoc d (expectedInvariantJacobian z v),← mul_assoc (expectedInvariantJacobian z v),
      hCancel,← mul_assoc d]
  · have hzero : F x=0 := hSupp x (lt_of_not_ge hz)
    simp only [hzero,mul_zero]

end NHBandPoisson
