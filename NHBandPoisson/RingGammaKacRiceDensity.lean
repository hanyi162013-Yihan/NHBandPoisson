module

public import NHBandPoisson.PinnedMarkRegressionIdentity
public import NHBandPoisson.RingKacRiceDensity
public import NHBandPoisson.RingRadialDensityComparison
public import NHBandPoisson.SpectralRowDensitySymmetry

/-! The adjacency-weighted overlap density as an exact Gaussian fiber integral. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def ringFiberShiftedMatrix (i : Site W ℓ) (p : RingEigenlineFiber i) (z : ℂ) :
    BandMatrix W ℓ :=
  let v := ringFiberVector i p.1
  conditionedMatrix v (z • v) p.2-z • 1

theorem measurable_ringFiberShiftedMatrix (i : Site W ℓ) :
    Measurable (fun p : RingEigenlineFiber i × ℂ ↦ ringFiberShiftedMatrix i p.1 p.2) := by
  let v (p : RingEigenlineFiber i × ℂ) := ringFiberVector i p.1.1
  have hv : Measurable v := (measurable_ringFiberVector i).comp measurable_fst.fst
  have hT : Measurable (fun p : RingEigenlineFiber i × ℂ ↦ ((v p,p.2 • v p),p.1.2)) :=
    (hv.prodMk (measurable_snd.smul hv)).prodMk measurable_fst.snd
  have hM := measurable_conditionedMatrix_joint.comp hT
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro c
  exact ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hM)).sub
    (measurable_snd.mul_const ((1 : BandMatrix W ℓ) r c))

noncomputable def ringGammaKacRiceDensity (i : Site W ℓ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ringFiberBaseWeight i p*ENNReal.ofReal (Real.exp (-ringFiberCost i p*‖z‖^2)*
    gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p z)) ∂ringFiberMeasure i

theorem measurable_ringGammaKacRiceIntegrand (i : Site W ℓ) :
    Measurable (fun p : RingEigenlineFiber i × ℂ ↦ ringFiberBaseWeight i p.1*
      ENNReal.ofReal (Real.exp (-ringFiberCost i p.1*‖p.2‖^2)*
        gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p.1 p.2))) := by
  have hC := (measurable_ringFiberCost i).comp (measurable_fst :
    Measurable (Prod.fst : RingEigenlineFiber i × ℂ → RingEigenlineFiber i))
  have hG := (continuous_gammaAdjugateNumerator Adjacent).measurable.comp
    (measurable_ringFiberShiftedMatrix i)
  exact ((measurable_ringFiberBaseWeight i).comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp ((hC.neg.mul (measurable_snd.norm.pow_const (2:ℕ))).exp.mul hG))

theorem ofReal_jacobianSq_mul_gammaAdjugateMark_eq
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (A : BandMatrix W ℓ) (i : Site W ℓ) (x : BandVector W ℓ)
    (hEigen : A *ᵥ pinnedVector i x=x i • pinnedVector i x)
    (hJ : (pinnedResidualJacobianMatrix A i x).det≠0) :
    ENNReal.ofReal (‖(pinnedResidualJacobianMatrix A i x).det‖^2)*gammaAdjugateMark R A (x i)=
      ENNReal.ofReal (gammaAdjugateNumerator R (A-x i • 1)) := by
  have hC := norm_det_pinnedResidualJacobian_eq_charpoly_coeff A i x hEigen
  have hd : ‖(A-x i • 1).charpoly.coeff 1‖≠0 := hC ▸ (norm_ne_zero_iff.mpr hJ)
  rw [hC,gammaAdjugateMark,← ENNReal.ofReal_mul (sq_nonneg _),← mul_div_assoc,
    mul_comm (_^2),mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]

set_option maxHeartbeats 2200000 in
theorem ae_ringMarkedDensity_one_eq_ringGammaKacRiceDensity (hW : 0<W) (hℓ : 4≤ℓ) (hℓ₀ : 0<ℓ) :
    boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1)
      =ᵐ[(volume : Measure ℂ)] ringGammaKacRiceDensity (firstBandSite hW hℓ₀) := by
  let i := firstBandSite hW hℓ₀
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let V (z : ℂ) (p : RingEigenlineFiber i) :=
    ringFiberBaseWeight i p*ENNReal.ofReal (Real.exp (-ringFiberCost i p*‖z‖^2)*
      gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p z))
  have hVJoint : Measurable (fun p : RingEigenlineFiber i × ℂ ↦ V p.2 p.1) :=
    measurable_ringGammaKacRiceIntegrand i
  have hV (z : ℂ) : Measurable (V z) := by
    let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,z)
    have hT : Measurable T := measurable_id.prodMk measurable_const
    change Measurable ((fun p : RingEigenlineFiber i × ℂ ↦ V p.2 p.1) ∘ T)
    exact hVJoint.comp hT
  have hL : Measurable (boxMarkedDensity P (fun _ ↦ 1)) :=
    (Finset.measurable_fun_sum _ (fun j _ ↦ measurable_boxRowMarkedDensity P j measurable_const)).const_mul _
  have hR : Measurable (ringGammaKacRiceDensity i) := by
    have hSwap : Measurable (fun p : ℂ × RingEigenlineFiber i ↦ V p.1 p.2) := by
      change Measurable ((fun p : RingEigenlineFiber i × ℂ ↦ V p.2 p.1) ∘ Prod.swap)
      exact hVJoint.comp measurable_swap
    exact hSwap.lintegral_prod_right' (ν := ringFiberMeasure i)
  refine ae_eq_of_lintegral_mul_spectralTest_eq hL hR ?_
  intro F hF
  let e := pinnedSpectralCoordinate i
  let ν := (volume : Measure (PinnedFreeCoordinates i)).restrict (pinnedFreeDomain i)
  let n := ((W*ℓ:ℕ):ℝ≥0∞)
  let G (z : ℂ) (A : BandMatrix W ℓ) := gammaAdjugateNumerator Adjacent (A-z • 1)
  let A (x : BandVector W ℓ) :=
    rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
      (∫⁻ b, ENNReal.ofReal (G (x i) (conditionedMatrix (pinnedVector i x) (x i • pinnedVector i x) b))
        ∂rowsLaw W ℓ)
  have hG : Continuous (fun p : ℂ × BandMatrix W ℓ ↦ G p.1 p.2) :=
    (continuous_gammaAdjugateNumerator Adjacent).comp (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hG₀ (z : ℂ) (B : BandMatrix W ℓ) : 0≤G z B := gammaAdjugateNumerator_nonneg ..
  have hA : Measurable A := by
    let v := pinnedVector i
    have hv : Measurable v := (continuous_pinnedVector i).measurable
    have hz : Measurable (fun x : BandVector W ℓ ↦ x i) := measurable_pi_apply i
    have hs : Measurable (fun x : BandVector W ℓ ↦ x i • v x) := hz.smul hv
    have hT : Measurable (fun p : BandVector W ℓ × BandRows W ℓ ↦ ((v p.1,p.1 i • v p.1),p.2)) :=
      ((hv.prodMk hs).comp measurable_fst).prodMk measurable_snd
    have hM := measurable_conditionedMatrix_joint.comp hT
    have hH := ENNReal.measurable_ofReal.comp (hG.measurable.comp ((hz.comp measurable_fst).prodMk hM))
    exact (measurable_rowActionDensity_joint.comp (hv.prodMk hs)).mul (hH.lintegral_prod_right')
  have hX : Measurable (fun x : BandVector W ℓ ↦ A x*F (x i)) := hA.mul (hF.comp (measurable_pi_apply i))
  have hChartTest : Measurable (fun x : BandVector W ℓ ↦ F (x i)) :=
    hF.comp (measurable_pi_apply i)
  have hSlice (z : ℂ) : Continuous (G z) :=
    (continuous_gammaAdjugateNumerator Adjacent).comp (continuous_id.sub continuous_const)
  have hJac (B : BandMatrix W ℓ) (x : BandVector W ℓ)
      (hEig : B *ᵥ pinnedVector i x=x i • pinnedVector i x)
      (hJ : (pinnedResidualJacobianMatrix B i x).det≠0) :
      ENNReal.ofReal (‖(pinnedResidualJacobianMatrix B i x).det‖^2)*
        gammaAdjugateMark Adjacent B (x i)=ENNReal.ofReal (G (x i) B) :=
    ofReal_jacobianSq_mul_gammaAdjugateMark_eq Adjacent B i x hEig hJ
  have hK := lintegral_matrixMarkedPinned_eq_regression_firstSite hW hℓ hℓ₀
    (measurable_gammaAdjugateMark Adjacent) G hSlice hG₀ hJac hChartTest
  change (∫⁻ B, ∑ j : Fin (Fintype.card (Site W ℓ)),
    gammaAdjugateMark Adjacent B (orderedEigenvalues B j)*F (pinnedCoordinates i (indexedRightEigenpair j B) i)
      ∂matrixLaw W ℓ) = ∫⁻ x in pinnedDomain i,A x*F (x i) at hK
  simp only [pinnedCoordinates_at_pin] at hK
  change (∫⁻ B, ∑ j : Fin (Fintype.card (Site W ℓ)),
    gammaAdjugateMark Adjacent B (orderedEigenvalues B j)*F (orderedEigenvalues B j)
      ∂matrixLaw W ℓ) = ∫⁻ x in pinnedDomain i,A x*F (x i) at hK
  have hMP := (measurePreserving_pinnedSpectralCoordinate_restrict i).symm e
  have hAB : Measurable (fun p : ℂ × PinnedFreeCoordinates i ↦ A (e.symm p)*F ((e.symm p) i)) :=
    hX.comp e.symm.measurable
  have hPoint (z : ℂ) (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
      n⁻¹*(A (e.symm (z,y))*F ((e.symm (z,y)) i))=(∫⁻ b, V z (y,b) ∂rowsLaw W ℓ)*F z := by
    let v := ringFiberVector i y
    let P := rowActionDensity v 0
    let Q := ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2))
    let K (b : BandRows W ℓ) := ENNReal.ofReal (G z (conditionedMatrix v (z • v) b))
    have hMass := blockMass_pos_of_coords_ne_zero hW v hy
    have hPin : (e.symm (z,y)) i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hVec : pinnedVector i (e.symm (z,y))=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
    have hAeq : A (e.symm (z,y))=(P*Q)*(∫⁻ b, K b ∂rowsLaw W ℓ) := by
      unfold A
      rw [hVec,hPin,rowActionDensity_at_smul_eq_gaussian_cost (by omega) hW v hMass]
    have hMeas : Measurable K := by
      let T (b : BandRows W ℓ) : RingEigenlineFiber i × ℂ := ((y,b),z)
      have hT : Measurable T := (measurable_const.prodMk measurable_id).prodMk measurable_const
      let g (p : RingEigenlineFiber i × ℂ) :=
        ENNReal.ofReal (gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p.1 p.2))
      have hg : Measurable g := ENNReal.measurable_ofReal.comp
        ((continuous_gammaAdjugateNumerator Adjacent).measurable.comp (measurable_ringFiberShiftedMatrix i))
      change Measurable (g ∘ T)
      exact hg.comp hT
    have hVeq (b : BandRows W ℓ) : V z (y,b)=(n⁻¹*P*Q)*K b := by
      change (n⁻¹*P)*ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2)*
        G z (conditionedMatrix v (z • v) b))=(n⁻¹*P*Q)*K b
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      unfold Q K
      ac_rfl
    rw [hAeq,hPin]
    simp_rw [hVeq,lintegral_const_mul _ hMeas]
    ac_rfl
  rw [lintegral_ringMarkedDensity_one_mul_test_eq_gamma hW hℓ hF,hK,← hMP.lintegral_comp hX,
    lintegral_prod _ hAB.aemeasurable]
  change n⁻¹*(∫⁻ z, ∫⁻ y, A (e.symm (z,y))*F ((e.symm (z,y)) i) ∂ν)=_
  rw [← lintegral_const_mul _ hAB.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hY : Measurable (fun y ↦ A (e.symm (z,y))*F ((e.symm (z,y)) i)) :=
    hAB.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hY]
  calc
    _ = ∫⁻ y, (∫⁻ b, V z (y,b) ∂rowsLaw W ℓ)*F z ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
      exact hPoint z y hy
    _ = _ := by
      have hIntegral : Measurable (fun y : PinnedFreeCoordinates i ↦ ∫⁻ b, V z (y,b) ∂rowsLaw W ℓ) :=
        (hV z).lintegral_prod_right' (ν := rowsLaw W ℓ)
      rw [lintegral_mul_const _ hIntegral]
      change (∫⁻ y, ∫⁻ b, V z (y,b) ∂rowsLaw W ℓ ∂ν)*F z=
        (∫⁻ p, V z p ∂ν.prod (rowsLaw W ℓ))*F z
      rw [lintegral_prod _ (hV z).aemeasurable]

end NHBandPoisson
