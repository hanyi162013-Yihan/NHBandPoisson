module

public import NHBandPoisson.LemmaFourFive
public import NHBandPoisson.RingPointwiseProfileIntegral
public import NHBandPoisson.RingGammaKacRiceDensity

/-! Lemma 4.5 on the normalized spectral slice at each bulk parameter. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ n : ℕ}

private theorem conditionalInverseOverlapMean_eq_logProfile (hW : 0<W) (hℓ : 3≤n+1)
    (z : ℂ) (hz : ‖z‖≤1) (a : Fin W) (v : BandVector W (n+1))
    (hv : ∀ b,0<blockMass v b) :
    conditionalInverseOverlapMean z v=
      conditionalInverseOverlapMean z (alignedVector a (pinnedProfileMass (logMassProfile v))) := by
  let m := blockMass v 0
  let c : ℂ := ((Real.sqrt m:ℂ))⁻¹
  have hm : 0<m := hv 0
  have hms := Real.sqrt_pos_of_pos hm
  have hc : c≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hms.ne')
  have hNorm : ‖c‖^2=m⁻¹ := by
    unfold c
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hms,inv_pow,Real.sq_sqrt hm.le]
  have hPos (b : Fin (n+1)) : 0<blockMass (c • v) b := by
    rw [blockMass_smul,hNorm]
    exact mul_pos (inv_pos.mpr hm) (hv b)
  rw [← conditionalInverseOverlapMean_smul z hc v]
  apply conditionalInverseOverlapMean_eq_of_blockMass hW hℓ z hz _ _ hPos
  funext b
  rw [blockMass_smul,hNorm,blockMass_alignedVector a _ _ (pinnedProfileMass_pos _ b).le]
  refine Fin.cases (?_ : m⁻¹*m=1) (fun j ↦ ?_) b
  · exact inv_mul_cancel₀ hm.ne'
  · simp only [pinnedProfileMass,Fin.cons_succ,logMassProfile,Real.exp_sub,Real.exp_log (hv _),
      div_eq_mul_inv]
    exact mul_comm _ _

noncomputable def ringLineInverseOverlap (i : Site W ℓ) (z : ℂ) (p : RingEigenlineFiber i) : ℝ≥0∞ :=
  ENNReal.ofReal (inverseOverlapByAdjugate (ringFiberShiftedMatrix i p z))

set_option maxHeartbeats 500000 in
theorem measurable_ringLineInverseOverlap (i : Site W ℓ) (z : ℂ) :
    Measurable (ringLineInverseOverlap i z) := by
  let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,z)
  let S (p : RingEigenlineFiber i × ℂ) := ringFiberShiftedMatrix i p.1 p.2
  have hT : Measurable T := measurable_id.prodMk measurable_const
  have hS : Measurable S := measurable_ringFiberShiftedMatrix i
  change Measurable (fun p ↦ ENNReal.ofReal (inverseOverlapByAdjugate (S (T p))))
  exact ENNReal.measurable_ofReal.comp ((measurable_inverseOverlapByAdjugate.comp hS).comp hT)

set_option maxHeartbeats 800000 in
private theorem lintegral_ringLineInverseOverlap_rows (hW : 0<W) (hℓ : 3≤ℓ)
    (i : Site W ℓ) (z : ℂ) (hz : ‖z‖≤1)
    (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
    (∫⁻ b,ringLineFiberIntegrand i z (y,b)*ringLineInverseOverlap i z (y,b) ∂rowsLaw W ℓ)=
      (∫⁻ b,ringLineFiberIntegrand i z (y,b) ∂rowsLaw W ℓ)*
        conditionalInverseOverlapMean z (ringFiberVector i y) := by
  let v := ringFiberVector i y
  let x := (pinnedSpectralCoordinate i).symm (z,y)
  let T (A : BandMatrix W ℓ) := matrixRegression v (z • v) A-z • 1
  let S (b : BandRows W ℓ) := ringFiberShiftedMatrix i (y,b) z
  let Q (B : BandMatrix W ℓ) := ‖B.charpoly.coeff 1‖^2
  let J (b : BandRows W ℓ) := ENNReal.ofReal (Q (S b))
  let M (b : BandRows W ℓ) := ringLineInverseOverlap i z (y,b)
  let C := ringFiberBaseWeight i (y,0)*ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2))
  have hv : ∀ k,0<blockMass v k := blockMass_pos_of_coords_ne_zero hW v hy
  have hS (b : BandRows W ℓ) : T (matrixFromRows b)=S b := by
    unfold T S ringFiberShiftedMatrix
    rw [matrixRegression_matrixFromRows]
  have hF (b : BandRows W ℓ) : ringLineFiberIntegrand i z (y,b)=C*J b := by
    have hV : pinnedVector i x=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
    have hZ : x i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hEig : conditionedMatrix v (z • v) b *ᵥ pinnedVector i x=x i • pinnedVector i x := by
      rw [hV,hZ]
      exact conditionedMatrix_mulVec_of_row_norm_pos v (z • v) (rowCoefficients_norm_sq_pos v hy) b
    have hJac := norm_det_pinnedResidualJacobian_eq_charpoly_coeff _ i x hEig
    rw [hZ] at hJac
    change ‖ringFiberJacobian i (y,b) z‖=‖(S b).charpoly.coeff 1‖ at hJac
    unfold ringLineFiberIntegrand gaussianHolomorphicWeight
    change ringFiberBaseWeight i (y,0)*ENNReal.ofReal
      (Real.exp (-ringFiberSpectralCost v*‖z‖^2)*‖ringFiberJacobian i (y,b) z‖^2)=_
    rw [hJac,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact (mul_assoc ..).symm
  have hT : Measurable T := ((continuous_matrixRegression _ _).sub continuous_const).measurable
  have hQ : Measurable Q := ((continuous_charpoly_coeff 1).norm.pow 2).measurable
  have hShift : Measurable S := by
    have h := hT.comp (measurable_matrixFromRows W ℓ)
    change Measurable (fun b : BandRows W ℓ ↦ T (matrixFromRows b)) at h
    simpa only [hS] using h
  have hJ : Measurable J := by
    change Measurable ((ENNReal.ofReal ∘ Q) ∘ S)
    exact (ENNReal.measurable_ofReal.comp hQ).comp hShift
  have hM : Measurable M := by
    change Measurable ((ENNReal.ofReal ∘ (inverseOverlapByAdjugate (W:=W) (ℓ:=ℓ))) ∘ S)
    exact (ENNReal.measurable_ofReal.comp measurable_inverseOverlapByAdjugate).comp hShift
  have hJD : (∫⁻ b,J b ∂rowsLaw W ℓ)=expectedInvariantJacobian z v := by
    unfold expectedInvariantJacobian
    change _=∫⁻ A,ENNReal.ofReal (Q (T A)) ∂matrixLaw W ℓ
    have hD : Measurable (fun A ↦ ENNReal.ofReal (Q (T A))) :=
      ENNReal.measurable_ofReal.comp (hQ.comp hT)
    rw [← rowsLaw_map_matrixFromRows,lintegral_map hD (measurable_matrixFromRows W ℓ)]
    simp only [J,hS]
  have hJM : (∫⁻ b,J b*M b ∂rowsLaw W ℓ)=
      ∫⁻ A,ENNReal.ofReal (Q (T A)*inverseOverlapByAdjugate (T A)) ∂matrixLaw W ℓ := by
    have hN : Measurable (fun A ↦ ENNReal.ofReal (Q (T A)*inverseOverlapByAdjugate (T A))) :=
      ENNReal.measurable_ofReal.comp ((hQ.comp hT).mul (measurable_inverseOverlapByAdjugate.comp hT))
    rw [← rowsLaw_map_matrixFromRows,lintegral_map hN (measurable_matrixFromRows W ℓ)]
    apply lintegral_congr
    intro b
    rw [hS,ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  have hPos := expectedInvariantJacobian_pos_ne_top hW hℓ z hz v hv
  simp_rw [hF,mul_assoc C]
  change (∫⁻ b,C*(J b*M b) ∂rowsLaw W ℓ)=
    (∫⁻ b,C*J b ∂rowsLaw W ℓ)*conditionalInverseOverlapMean z v
  have hProd : Measurable (fun b ↦ J b*M b) := hJ.mul hM
  rw [lintegral_const_mul _ hProd,lintegral_const_mul _ hJ,hJD,hJM]
  let N := ∫⁻ A,ENNReal.ofReal (Q (T A)*inverseOverlapByAdjugate (T A)) ∂matrixLaw W ℓ
  let D := expectedInvariantJacobian z v
  change C*N=(C*D)*(N/D)
  have hCancel : D*(N/D)=N := by
    rw [div_eq_mul_inv,mul_comm N _,← mul_assoc,ENNReal.mul_inv_cancel hPos.1.ne' hPos.2,one_mul]
  rw [mul_assoc C D,hCancel]

noncomputable def inverseOverlapLogProfileMean (m n : ℕ) (z : ℂ) (u : Fin n → ℝ) : ℝ≥0∞ :=
  conditionalInverseOverlapMean z (alignedVector (0:Fin (m+1)) (pinnedProfileMass u))

set_option maxHeartbeats 800000 in
theorem measurable_inverseOverlapLogProfileMean (m n : ℕ) (z : ℂ) :
    Measurable (inverseOverlapLogProfileMean m n z) := by
  let v (u : Fin n → ℝ) : BandVector (m+1) (n+1) := alignedVector 0 (pinnedProfileMass u)
  have hv : Measurable v := ((continuous_alignedVector (ℓ:=n+1) (0:Fin (m+1))).comp
    (continuous_pinnedProfileMass (k:=n))).measurable
  let T (u : Fin n → ℝ) : ℂ × BandVector (m+1) (n+1) := (z,v u)
  let H (p : ℂ × BandVector (m+1) (n+1)) := conditionalInverseOverlapMean p.1 p.2
  have hT : Measurable T := measurable_const.prodMk hv
  have hH : Measurable H := measurable_conditionalInverseOverlapMean
  change Measurable (H ∘ T)
  exact hH.comp hT

theorem inverseOverlapLogProfileMean_le_four (m n : ℕ) (z : ℂ) (hz : ‖z‖≤1) (u : Fin n → ℝ) :
    inverseOverlapLogProfileMean m n z u≤4 := by
  apply conditionalInverseOverlapMean_le_four (by omega) (by omega) z hz
  intro b
  rw [blockMass_alignedVector _ _ _ (pinnedProfileMass_pos u b).le]
  exact pinnedProfileMass_pos u b

theorem inverseOverlapLogProfileMean_zero (m n : ℕ) (hℓ : 3≤n+1) (u : Fin n → ℝ) :
    inverseOverlapLogProfileMean m n 0 u=1 := by
  apply conditionalInverseOverlapMean_zero (by omega) hℓ
  intro b
  rw [blockMass_alignedVector _ _ _ (pinnedProfileMass_pos u b).le]
  exact pinnedProfileMass_pos u b

set_option maxHeartbeats 700000 in
theorem lintegral_ringLineInverseOverlap_profile (m n : ℕ) (hℓ : 3≤n+1)
    (z : ℂ) (hz : ‖z‖≤1) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (n+1) := (0,0)
    (∫⁻ p,ringLineFiberIntegrand i z p*
      (ringLineInverseOverlap i z p*F (logMassProfile (ringFiberVector i p.1))) ∂ringFiberMeasure i)=
      ((((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth m n)*
        ∫⁻ u,logProfileWeightWidth m n (z,u)*(inverseOverlapLogProfileMean m n z u*F u) := by
  intro i
  let U (y : PinnedFreeCoordinates i) := logMassProfile (ringFiberVector i y)
  let V (u : Fin n → ℝ) := inverseOverlapLogProfileMean m n z u*F u
  let J := ringLineFiberIntegrand i z
  let M := ringLineInverseOverlap i z
  have hU : Measurable U := measurable_logMassProfile.comp (measurable_ringFiberVector i)
  have hV : Measurable V := (measurable_inverseOverlapLogProfileMean m n z).mul hF
  have hJ : Measurable J := measurable_ringLineFiberIntegrand i z
  have hM : Measurable M := measurable_ringLineInverseOverlap i z
  calc
    _ = ∫⁻ p,J p*V (U p.1) ∂ringFiberMeasure i := by
      have hMarked : Measurable (fun p : RingEigenlineFiber i ↦ J p*(M p*F (U p.1))) :=
        hJ.mul (hM.mul (hF.comp (hU.comp measurable_fst)))
      have hMean : Measurable (fun p : RingEigenlineFiber i ↦ J p*V (U p.1)) :=
        hJ.mul (hV.comp (hU.comp measurable_fst))
      change (∫⁻ p,J p*(M p*F (U p.1)) ∂ringFiberMeasure i)=_
      unfold ringFiberMeasure
      rw [lintegral_prod _ hMarked.aemeasurable,lintegral_prod _ hMean.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
      have hPair : Measurable (fun b : BandRows (m+1) (n+1) ↦ (y,b)) :=
        measurable_const.prodMk measurable_id
      have h₁ : Measurable (fun b ↦ J (y,b)*M (y,b)) := (hJ.comp hPair).mul (hM.comp hPair)
      have h₂ : Measurable (fun b ↦ J (y,b)) := hJ.comp hPair
      simp_rw [← mul_assoc (J (y,_))]
      rw [lintegral_mul_const _ h₁,lintegral_mul_const _ h₂]
      change (∫⁻ b,ringLineFiberIntegrand i z (y,b)*ringLineInverseOverlap i z (y,b) ∂rowsLaw _ _)*F (U y)=_
      rw [lintegral_ringLineInverseOverlap_rows (by omega) hℓ i z hz y hy]
      have hProfile := conditionalInverseOverlapMean_eq_logProfile (by omega : 0<m+1) hℓ z hz 0
        (ringFiberVector i y) (blockMass_pos_of_coords_ne_zero (by omega) _ hy)
      rw [hProfile]
      exact mul_assoc ..
    _ = _ := lintegral_ringKacRice_profile m n hℓ z hV

private theorem measurable_ringLineFiberIntegrand_joint (i : Site W ℓ) :
    Measurable (fun p : ℂ × RingEigenlineFiber i ↦ ringLineFiberIntegrand i p.1 p.2) := by
  have hC := (measurable_ringFiberCost i).comp
    (measurable_snd : Measurable (Prod.snd : ℂ × RingEigenlineFiber i → _))
  have hJ := (measurable_ringFiberJacobian_joint i).comp measurable_swap
  exact ((measurable_ringFiberBaseWeight i).comp measurable_snd).mul
    (ENNReal.measurable_ofReal.comp ((hC.neg.mul (measurable_fst.norm.pow_const (2:ℕ))).exp.mul
      (hJ.norm.pow_const (2:ℕ))))

/-- The full Gaussian fiber of a periodic eigenpair at a prescribed spectral point. -/
noncomputable def ringPointwiseEigenpairFiberLaw (i : Site W ℓ) (z : ℂ) : Measure (RingEigenlineFiber i) :=
  normalizedDensityMeasure (ringFiberMeasure i) (fun p : ℂ × RingEigenlineFiber i ↦
    ringLineFiberIntegrand i p.1 p.2) (0,0) z

theorem isProbabilityMeasure_ringPointwiseEigenpairFiberLaw (hW : 0<W) (hℓ : 4≤ℓ)
    (i : Site W ℓ) (z : ℂ) : IsProbabilityMeasure (ringPointwiseEigenpairFiberLaw i z) := by
  apply isProbabilityMeasure_normalizedDensityMeasure
  change ringKacRiceDensity i z≠⊤
  rw [ringKacRiceDensity_eq_finiteRingDensity hW hℓ]
  exact finiteRingDensity_ne_top hW (by omega) z

set_option maxHeartbeats 800000 in
/-- On a fixed spectral slice, integration against arbitrary mass tests gives
the conditional mean in Lemma 4.5. The mean is at most four and equals one
at the origin by the pointwise log-profile formulas. -/
theorem lintegral_ringPointwiseEigenpairFiberLaw_inverseOverlap (m n : ℕ) (hℓ : 4≤n+1)
    (z : ℂ) (hz : ‖z‖≤1) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (n+1) := (0,0)
    (∫⁻ p,ringLineInverseOverlap i z p*F (logMassProfile (ringFiberVector i p.1))
        ∂ringPointwiseEigenpairFiberLaw i z)=
      ∫⁻ u,inverseOverlapLogProfileMean m n z u*F u ∂pinnedLogProfileLaw m n z := by
  intro i
  let c := ((((m+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth m n)
  let Z := pinnedProfilePartition m n z
  have hZ : Z≠0 := (pinnedProfilePartition_pos m n (by omega) z hz).ne'
  have hZ' : Z≠⊤ := pinnedProfilePartition_ne_top m n hℓ z
  have hc : c≠0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (pinnedChartMassConstantWidth_ne_zero m n)
  have hc' : c≠⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
    (pinnedChartMassConstantWidth_ne_top m n)
  have hPart : densityPartition (ringFiberMeasure i)
      (fun p : ℂ × RingEigenlineFiber i ↦ ringLineFiberIntegrand i p.1 p.2) z=c*Z :=
    ringKacRiceDensity_eq_profilePartition m n (by omega) z
  have hFibre : Measurable (fun p : RingEigenlineFiber i ↦ ringLineInverseOverlap i z p*
      F (logMassProfile (ringFiberVector i p.1))) := (measurable_ringLineInverseOverlap i z).mul
    (hF.comp (measurable_logMassProfile.comp ((measurable_ringFiberVector i).comp measurable_fst)))
  have hProfile : Measurable (fun u ↦ inverseOverlapLogProfileMean m n z u*F u) :=
    (measurable_inverseOverlapLogProfileMean m n z).mul hF
  unfold ringPointwiseEigenpairFiberLaw
  rw [lintegral_normalizedDensityMeasure _ (measurable_ringLineFiberIntegrand_joint i)
    (hPart ▸ mul_ne_zero hc hZ) hFibre,lintegral_ringLineInverseOverlap_profile m n (by omega) z hz hF,
    lintegral_logProfileWeight_eq_partition_mul m n hℓ z hProfile,hPart]
  change (c*Z)⁻¹*(c*(Z*(_ : ℝ≥0∞)))=_
  rw [← mul_assoc c,← mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero hc hZ) (ENNReal.mul_ne_top hc' hZ'),one_mul]

end NHBandPoisson
