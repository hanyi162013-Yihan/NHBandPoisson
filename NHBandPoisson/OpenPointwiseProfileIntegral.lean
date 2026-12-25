module

public import NHBandPoisson.OpenKacRiceDensityIdentity
public import NHBandPoisson.OpenRightProfileLaw
public import NHBandPoisson.FreeRingFiberChart

/-! The ordinary path's pointwise Kac--Rice fiber has the same
log-profile weight that appears in its joint spectral counting law. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem measurable_openKacRiceIntegrand_at (i : Site W ℓ) (z : ℂ) :
    Measurable (openKacRiceIntegrand i z) := by
  let T (p : OpenEigenlineFiber i) : OpenEigenlineFiber i × ℂ := (p,z)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  change Measurable ((fun p : OpenEigenlineFiber i × ℂ ↦ openKacRiceIntegrand i p.2 p.1) ∘ T)
  exact (measurable_openKacRiceIntegrand i).comp hT

theorem lintegral_openKacRiceIntegrand_rows (hW : 0<W) (i : Site W ℓ)
    (z : ℂ) (y : PinnedFreeCoordinates i) (hy : y∈pinnedFreeDomain i) :
    let x := (pinnedSpectralCoordinate i).symm (z,y)
    (∫⁻ b,openKacRiceIntegrand i z (y,b) ∂openKernelRowsLaw W ℓ)=
      ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*(openProjectiveActionWeight (pinnedVector i x) z*expectedOpenPinnedSquaredJacobian i x) := by
  intro x
  let v := ringFiberVector i y
  let P := openProjectiveActionWeight v 0
  let Q := ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2))
  let K (b : OpenKernelRows W ℓ) := ENNReal.ofReal (‖openFiberJacobian i (y,b) z‖^2)
  let N := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hVec : pinnedVector i x=v := pinnedVector_symm_spectral_eq_ringFiberVector i z y
  have hK : Measurable K := by
    let U (b : OpenKernelRows W ℓ) : OpenEigenlineFiber i × ℂ := ((y,b),z)
    have hU : Measurable U := (measurable_const.prodMk measurable_id).prodMk measurable_const
    let J (p : OpenEigenlineFiber i × ℂ) := openFiberJacobian i p.1 p.2
    have hJ : Measurable J := measurable_openFiberJacobian_joint i
    exact ENNReal.measurable_ofReal.comp (((hJ.comp hU).norm).pow_const (2:ℕ))
  have hEq (b : OpenKernelRows W ℓ) :
      openKacRiceIntegrand i z (y,b)=(N*(P*Q))*K b := by
    change (N*P)*ENNReal.ofReal (Real.exp (-openFiberSpectralCost v*‖z‖^2)*
      ‖openFiberJacobian i (y,b) z‖^2)=_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    unfold Q K
    ac_rfl
  have hJac : expectedOpenPinnedSquaredJacobian i x=∫⁻ b,K b ∂openKernelRowsLaw W ℓ := rfl
  simp_rw [hEq]
  rw [lintegral_const_mul _ hK,hJac,hVec,openProjectiveActionWeight_eq_gaussian_cost hW v hy]
  exact mul_assoc ..

set_option maxHeartbeats 1600000 in
theorem lintegral_openKacRice_profile (k n : ℕ) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ p,openKacRiceIntegrand i z p*F (logMassProfile (ringFiberVector i p.1)) ∂openFiberMeasure i)=
      ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth k n)*
        ∫⁻ u,openRightUnmarkedLogWeight k n z u*F u := by
  intro i
  let A := (((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹
  let e := freeRingFiberChart k n
  let X := PinnedFreeCoordinates i
  let μ : Measure X := volume
  let Y := FreeBlockChart k n
  let J (p : Y) := separatedProfileRadialWeight p*
    (openRightUnmarkedLogWeight k n z (separatedLogMassProfile p)*F (separatedLogMassProfile p))
  let K (u : Fin n → ℝ) := openRightUnmarkedLogWeight k n z u*F u
  have hK : Measurable K := by
    have hL : Measurable (fun u : Fin n → ℝ ↦ openRightUnmarkedLogWeight k n z u) := by
      let T (u : Fin n → ℝ) : ℂ × (Fin n → ℝ) := (z,u)
      have hT : Measurable T := measurable_const.prodMk measurable_id
      change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedLogWeight k n p.1 p.2) ∘ T)
      exact (measurable_openRightUnmarkedLogWeight k n).comp hT
    exact hL.mul hF
  have hJ : Measurable J := (measurable_separatedProfileRadialWeight k n).mul
    (hK.comp (measurable_separatedLogMassProfile k n))
  let L (y : X) := F (logMassProfile (ringFiberVector i y))
  have hL : Measurable L := hF.comp (measurable_logMassProfile.comp (measurable_ringFiberVector i))
  have hP : Measurable (fun p : OpenEigenlineFiber i ↦ openKacRiceIntegrand i z p*L p.1) :=
    (measurable_openKacRiceIntegrand_at i z).mul (hL.comp measurable_fst)
  unfold openFiberMeasure
  change (∫⁻ p,openKacRiceIntegrand i z p*L p.1 ∂(μ.restrict (pinnedFreeDomain i)).prod
    (openKernelRowsLaw (k+1) (n+1)))=_
  rw [lintegral_prod _ hP.aemeasurable]
  have hInt :
      (∫⁻ y in pinnedFreeDomain i,∫⁻ b,openKacRiceIntegrand i z (y,b)*L y
        ∂openKernelRowsLaw (k+1) (n+1))=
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
    have hG : Measurable (fun b : OpenKernelRows (k+1) (n+1) ↦ openKacRiceIntegrand i z (y,b)) := by
      change Measurable (openKacRiceIntegrand i z ∘ fun b : OpenKernelRows (k+1) (n+1) ↦ (y,b))
      exact (measurable_openKacRiceIntegrand_at i z).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hG,lintegral_openKacRiceIntegrand_rows (by omega : 0<k+1) i z y hy]
    have hP := openProjectiveWeight_expectedJacobian_eq_logWeight k n i x hX
    rw [hPin] at hP
    change A*(openProjectiveActionWeight (pinnedVector i x) z*expectedOpenPinnedSquaredJacobian i x)*L y=_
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

noncomputable def openPinnedProfilePartition (k n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ u,openRightUnmarkedLogWeight k n z u

theorem measurable_openPinnedProfilePartition (k n : ℕ) :
    Measurable (openPinnedProfilePartition k n) :=
  (measurable_openRightUnmarkedLogWeight k n).lintegral_prod_right'

theorem openKacRiceDensity_eq_profilePartition (k n : ℕ) (z : ℂ) :
    openKacRiceDensity ((0,0) : Site (k+1) (n+1)) z=
      ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth k n)*openPinnedProfilePartition k n z := by
  simpa only [mul_one,openKacRiceDensity,openPinnedProfilePartition] using
    lintegral_openKacRice_profile k n z (measurable_const (a := (1:ℝ≥0∞)))

end NHBandPoisson
