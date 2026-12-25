module

public import NHBandPoisson.RingDensityLocalVariation
public import NHBandPoisson.UnfoldedRingMean
public import NHBandPoisson.PinnedLineKernel
public import NHBandPoisson.FreeRingFiberChart

/-! The ring density and joint profile use the same pointwise slice at every spectral parameter. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def ringLineFiberIntegrand (i : Site W ℓ) (z : ℂ) (p : RingEigenlineFiber i) : ℝ≥0∞ :=
  ringFiberBaseWeight i p*ENNReal.ofReal
    (gaussianHolomorphicWeight (ringFiberCost i p) (ringFiberJacobian i p) z)

theorem measurable_ringLineFiberIntegrand (i : Site W ℓ) (z : ℂ) :
    Measurable (ringLineFiberIntegrand i z) := by
  let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,z)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  let J (p : RingEigenlineFiber i × ℂ) := ringFiberJacobian i p.1 p.2
  have hJ : Measurable J := measurable_ringFiberJacobian_joint i
  have hF : Measurable (fun p : RingEigenlineFiber i ↦ ‖ringFiberJacobian i p z‖^2) :=
    (hJ.comp hT).norm.pow_const (2:ℕ)
  exact (measurable_ringFiberBaseWeight i).mul (ENNReal.measurable_ofReal.comp
    (((measurable_ringFiberCost i).neg.mul_const (‖z‖^2)).exp.mul hF))

theorem lintegral_ringLineFiber_rows (hW : 0<W) (hℓ : 3≤ℓ) (i : Site W ℓ)
    (z : ℂ) (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
    let x := (pinnedSpectralCoordinate i).symm (z,y)
    (∫⁻ b,ringLineFiberIntegrand i z (y,b) ∂rowsLaw W ℓ)=
      ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*(rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*
        expectedPinnedSquaredJacobian i x) := by
  intro x
  let v := ringFiberVector i y
  let P := rowActionDensity v 0
  let Q := ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2))
  let K (b : BandRows W ℓ) := ENNReal.ofReal (‖ringFiberJacobian i (y,b) z‖^2)
  let N := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hVec : pinnedVector i x=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
  have hPin : x i=z := pinnedSpectralCoordinate_symm_pin i z y
  have hMass := blockMass_pos_of_coords_ne_zero hW v hy
  have hK : Measurable K := by
    let U (b : BandRows W ℓ) : RingEigenlineFiber i × ℂ := ((y,b),z)
    have hU : Measurable U := (measurable_const.prodMk measurable_id).prodMk measurable_const
    let J (p : RingEigenlineFiber i × ℂ) := ringFiberJacobian i p.1 p.2
    have hJ : Measurable J := measurable_ringFiberJacobian_joint i
    exact ENNReal.measurable_ofReal.comp (((hJ.comp hU).norm).pow_const (2:ℕ))
  have hEq (b : BandRows W ℓ) : ringLineFiberIntegrand i z (y,b)=(N*(P*Q))*K b := by
    change (N*P)*ENNReal.ofReal (Real.exp (-ringFiberSpectralCost v*‖z‖^2)*
      ‖ringFiberJacobian i (y,b) z‖^2)=_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    unfold Q K
    ac_rfl
  have hJac : expectedPinnedSquaredJacobian i x=∫⁻ b,K b ∂rowsLaw W ℓ := by
    unfold expectedPinnedSquaredJacobian
    rw [hPin,hVec]
    rfl
  simp_rw [hEq]
  rw [lintegral_const_mul _ hK,hJac,hPin,hVec,rowActionDensity_at_smul_eq_gaussian_cost hℓ hW v hMass]
  exact mul_assoc ..

theorem ringActionWeight_expectedJacobian_eq_logWeight (k n : ℕ) (hℓ : 3≤n+1)
    (i : Site (k+1) (n+1)) (x : BandVector (k+1) (n+1)) (hx : x∈pinnedDomain i) :
    rowActionDensity (pinnedVector i x) (x i • pinnedVector i x)*expectedPinnedSquaredJacobian i x =
      (∏ b, (ENNReal.ofReal (blockMass (pinnedVector i x) b ^ (k+1)))⁻¹) *
        logProfileWeightWidth k n (x i,logMassProfile (pinnedVector i x)) := by
  let v := pinnedVector i x
  let z := x i
  let m (b : Fin (n+1)) := blockMass v b ^ (k+1)
  have hW : 0<k+1 := Nat.succ_pos _
  have hv : ∀ b,0<blockMass v b := blockMass_pos_of_coords_ne_zero hW v hx
  have hm (b : Fin (n+1)) : 0<m b := pow_pos (hv b) _
  have hmp : 0<∏ b,m b := Finset.prod_pos fun b _ ↦ hm b
  have hInv : (ENNReal.ofReal (∏ b,m b))⁻¹=∏ b,(ENNReal.ofReal (m b))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hmp,← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ inv_nonneg.mpr (hm b).le)]
    exact Finset.prod_congr rfl fun b _ ↦ ENNReal.ofReal_inv_of_pos (hm b)
  change rowActionDensity v (z • v)*expectedPinnedSquaredJacobian i x=_
  rw [expectedPinnedSquaredJacobian_eq_invariant i hx,
    expectedInvariantJacobian_eq_logProfile z 0 v hv,
    rowActionDensity_at_smul_eq_periodicEnergy hℓ hW v hv z,logMassIncrements_eq_pinnedProfile v]
  unfold logProfileWeightWidth profileSpectralWeightWidth profileGibbsEnergyWidth profileJacobianWidth
  change _ = (∏ b, (ENNReal.ofReal (m b))⁻¹) * _
  rw [ENNReal.ofReal_div_of_pos hmp, ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, hInv]
  dsimp only [z,v]
  ac_rfl

set_option maxHeartbeats 1600000 in
theorem lintegral_ringKacRice_profile (k n : ℕ) (hℓ : 3≤n+1) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ p,ringLineFiberIntegrand i z p*F (logMassProfile (ringFiberVector i p.1)) ∂ringFiberMeasure i)=
      ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth k n)*
        ∫⁻ u,logProfileWeightWidth k n (z,u)*F u := by
  intro i
  let A := (((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹
  let e := freeRingFiberChart k n
  let X := PinnedFreeCoordinates i
  let μ : Measure X := volume
  let Y := FreeBlockChart k n
  let J (p : Y) := separatedProfileRadialWeight p*
    (logProfileWeightWidth k n (z,separatedLogMassProfile p)*F (separatedLogMassProfile p))
  let K (u : Fin n → ℝ) := logProfileWeightWidth k n (z,u)*F u
  have hK : Measurable K := by
    have hL : Measurable (fun u : Fin n → ℝ ↦ logProfileWeightWidth k n (z,u)) := by
      let T (u : Fin n → ℝ) : ℂ × (Fin n → ℝ) := (z,u)
      have hT : Measurable T := measurable_const.prodMk measurable_id
      change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ logProfileWeightWidth k n p) ∘ T)
      exact (measurable_logProfileWeightWidth k n).comp hT
    exact hL.mul hF
  have hJ : Measurable J := (measurable_separatedProfileRadialWeight k n).mul
    (hK.comp (measurable_separatedLogMassProfile k n))
  let L (y : X) := F (logMassProfile (ringFiberVector i y))
  have hL : Measurable L := hF.comp (measurable_logMassProfile.comp (measurable_ringFiberVector i))
  have hP : Measurable (fun p : RingEigenlineFiber i ↦ ringLineFiberIntegrand i z p*L p.1) :=
    (measurable_ringLineFiberIntegrand i z).mul (hL.comp measurable_fst)
  unfold ringFiberMeasure
  change (∫⁻ p,ringLineFiberIntegrand i z p*L p.1 ∂(μ.restrict (pinnedFreeDomain i)).prod
    (rowsLaw (k+1) (n+1)))=_
  rw [lintegral_prod _ hP.aemeasurable]
  have hInt :
      (∫⁻ y in pinnedFreeDomain i,∫⁻ b,ringLineFiberIntegrand i z (y,b)*L y
        ∂rowsLaw (k+1) (n+1))=
      ∫⁻ y in pinnedFreeDomain i,A*J (e y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_pinnedFreeDomain i)] with y hy
    let x := (pinnedSpectralCoordinate i).symm (z,y)
    have hX : x∈pinnedDomain i := by
      change ∀ j,pinnedVector i x j≠0
      rw [pinnedVector_symm_spectral_eq_ringFiberVector]
      exact hy
    have hPin : x i=z := pinnedSpectralCoordinate_symm_pin i z y
    have hV : pinnedVector i x=ringFiberVector i y := pinnedVector_symm_spectral_eq_ringFiberVector i z y
    have hG : Measurable (fun b : BandRows (k+1) (n+1) ↦ ringLineFiberIntegrand i z (y,b)) := by
      change Measurable (ringLineFiberIntegrand i z ∘ fun b : BandRows (k+1) (n+1) ↦ (y,b))
      exact (measurable_ringLineFiberIntegrand i z).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hG,lintegral_ringLineFiber_rows (by omega : 0<k+1) hℓ i z y hy]
    have hP := ringActionWeight_expectedJacobian_eq_logWeight k n hℓ i x hX
    rw [hPin] at hP
    change A*(rowActionDensity (pinnedVector i x) (z • pinnedVector i x)*expectedPinnedSquaredJacobian i x)*L y=_
    rw [hP]
    have hSep : (spectralFreeBlockChart k n x).2=e y :=
      by
        change (spectralFreeBlockChart k n ((pinnedSpectralCoordinate (0,0)).symm (z,y))).2=
          freeRingFiberChart k n y
        rw [spectralFreeBlockChart_symm_pinnedSpectralCoordinate]
    have hR : separatedProfileRadialWeight (spectralFreeBlockChart k n x).2=
        ∏ a, (ENNReal.ofReal (blockMass (pinnedVector i x) a^(k+1)))⁻¹ :=
      separatedProfileRadialWeight_eq k n x
    have hLog : separatedLogMassProfile (spectralFreeBlockChart k n x).2=logMassProfile (pinnedVector i x) :=
      separatedLogMassProfile_eq k n x
    unfold J L
    rw [← hSep,hR,hLog,hV]
    ac_rfl
  rw [hInt,Measure.restrict_eq_self_of_ae_mem (ae_mem_pinnedFreeDomain_volume i)]
  change (∫⁻ y : X,A*(J ∘ e) y)=_
  rw [lintegral_const_mul _ (hJ.comp (measurable_freeRingFiberChart k n))]
  simp only [Function.comp_apply]
  rw [(measurePreserving_freeRingFiberChart k n).lintegral_comp hJ]
  change A*(∫⁻ p : Y,separatedProfileRadialWeight p*K (separatedLogMassProfile p))=_
  rw [lintegral_separatedProfile_radial_volume k n hK,← mul_assoc]

theorem ringKacRiceDensity_eq_profilePartition (k n : ℕ) (hℓ : 3≤n+1) (z : ℂ) :
    ringKacRiceDensity ((0,0) : Site (k+1) (n+1)) z =
      ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth k n)*pinnedProfilePartition k n z := by
  simpa only [mul_one,ringKacRiceDensity,ringLineFiberIntegrand,pinnedProfilePartition] using
    lintegral_ringKacRice_profile k n hℓ z (measurable_const (a := (1:ℝ≥0∞)))

theorem ringKacRiceDensity_eq_finiteRingDensity (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ringKacRiceDensity i=finiteRingDensity W ℓ := by
  funext z
  have h := congrFun (finiteRingDensity_toReal_eq_ringKacRiceDensity hW hℓ i) z
  have hp : 0<finiteRingDensity W ℓ z := by
    unfold finiteRingDensity
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (gaussianSpectrumDensity_pos _ hW (by omega) (traceShiftVariance_pos hW (by omega)) z).ne')
  have hpr := ENNReal.toReal_pos hp.ne' (finiteRingDensity_ne_top hW (by omega) z)
  have hnt : ringKacRiceDensity i z≠⊤ := by
    intro he
    rw [he,ENNReal.toReal_top] at h
    exact hpr.ne' h
  rw [← ENNReal.ofReal_toReal hnt,← h,ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW (by omega) z)]

theorem pinnedProfilePartition_pos_allSpectral (k n : ℕ) (hℓ : 4≤n+1) (z : ℂ) :
    0<pinnedProfilePartition k n z := by
  have h := ringKacRiceDensity_eq_profilePartition k n (by omega) z
  rw [ringKacRiceDensity_eq_finiteRingDensity (Nat.succ_pos k) hℓ] at h
  have hp : 0<finiteRingDensity (k+1) (n+1) z := by
    unfold finiteRingDensity
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (gaussianSpectrumDensity_pos _ (Nat.succ_pos k) (Nat.succ_pos n)
        (traceShiftVariance_pos (Nat.succ_pos k) (Nat.succ_pos n)) z).ne')
  rw [h] at hp
  exact pos_iff_ne_zero.mpr (fun he ↦ hp.ne' (by rw [he,mul_zero]))

end NHBandPoisson
