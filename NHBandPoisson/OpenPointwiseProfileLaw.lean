module

public import NHBandPoisson.OpenPointwiseProfileIntegral
public import NHBandPoisson.GaussianMixtureDensityComparison
public import NHBandPoisson.PointwiseProfileLaw

/-! The ordinary open chain has a finite positive profile partition at
every spectral point and a pointwise conditional log-profile law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem finiteOpenDensity_pos (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    0<finiteOpenDensity W ℓ z := by
  unfold finiteOpenDensity
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (gaussianSpectrumDensity_pos _ hW hℓ (traceShiftVariance_pos hW hℓ) z).ne')

theorem finiteOpenDensity_ne_top (hW : 0<W) (hℓ : 0<ℓ) (z : ℂ) :
    finiteOpenDensity W ℓ z≠⊤ := by
  unfold finiteOpenDensity
  have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN)
    (gaussianSpectrumDensity_ne_top _ (traceShiftVariance_pos hW hℓ) z)

set_option maxHeartbeats 1400000 in
theorem openKacRiceDensity_eq_finiteOpenDensity (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    openKacRiceDensity i=finiteOpenDensity W ℓ := by
  let μ := expectedSpectrum (openMatrixLaw W ℓ)
  let : IsFiniteMeasure μ := by unfold μ expectedSpectrum; infer_instance
  have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  have hInt : (∫⁻ w,finiteOpenDensity W ℓ w)≠⊤ := by
    have h := lintegral_finiteOpenDensity_mul_test_eq hW hℓ (fun _ ↦ 1) measurable_const
    simp only [mul_one,lintegral_const,one_mul] at h
    rw [h]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) (measure_ne_top μ _)
  have hAe := ae_finiteOpenDensity_eq_openKacRiceDensity hW hℓ i
  have hMass : (∫⁻ w,openKacRiceDensity i w)≠⊤ := (lintegral_congr_ae hAe) ▸ hInt
  have hCont : Continuous (fun z ↦ (openKacRiceDensity i z).toReal) :=
    continuous_gaussianHolomorphicMixture_toReal (openFiberMeasure i) (openFiberBaseWeight i)
      (openFiberCost i) (openFiberJacobian i) (measurable_openFiberBaseWeight i) (measurable_openFiberCost i)
      (measurable_openFiberJacobian_joint i) (differentiable_openFiberJacobian i)
      (fun _ ↦ openFiberSpectralCost_nonneg _) (by positivity : 0≤((W*ℓ:ℕ):ℝ))
      (fun _ ↦ openFiberSpectralCost_le _) hMass
  have hEq := Measure.eq_of_ae_eq (hAe.mono fun _ h ↦ congrArg ENNReal.toReal h)
    (continuous_finiteOpenDensity_toReal hW hℓ) hCont
  funext z
  have hPoint := congrFun hEq z
  have hp : 0<(finiteOpenDensity W ℓ z).toReal :=
    ENNReal.toReal_pos (finiteOpenDensity_pos hW hℓ z).ne' (finiteOpenDensity_ne_top hW hℓ z)
  have hNe : openKacRiceDensity i z≠⊤ := by
    intro he
    rw [he,ENNReal.toReal_top] at hPoint
    exact hp.ne' hPoint
  rw [← ENNReal.ofReal_toReal hNe,← hPoint,ENNReal.ofReal_toReal (finiteOpenDensity_ne_top hW hℓ z)]

theorem openPinnedProfilePartition_pos_ne_top (k n : ℕ) (z : ℂ) :
    0<openPinnedProfilePartition k n z ∧ openPinnedProfilePartition k n z≠⊤ := by
  let A := ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹*pinnedChartMassConstantWidth k n)
  have hA₀ : A≠0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (pinnedChartMassConstantWidth_ne_zero k n)
  have hD := openKacRiceDensity_eq_profilePartition k n z
  rw [openKacRiceDensity_eq_finiteOpenDensity (by omega : 0<k+1) (by omega : 0<n+1)] at hD
  change finiteOpenDensity (k+1) (n+1) z=A*openPinnedProfilePartition k n z at hD
  refine ⟨?_,?_⟩
  · have h := finiteOpenDensity_pos (by omega : 0<k+1) (by omega : 0<n+1) z
    exact lt_of_le_of_ne zero_le fun h0 ↦ by rw [h0.symm,mul_zero] at hD; exact h.ne' hD
  · intro ht
    rw [ht,ENNReal.mul_top hA₀] at hD
    exact finiteOpenDensity_ne_top (by omega : 0<k+1) (by omega : 0<n+1) z hD

noncomputable def openPinnedLogProfileLaw (k n : ℕ) (z : ℂ) : Measure (Fin n → ℝ) :=
  normalizedDensityMeasure volume (fun p ↦ openRightUnmarkedLogWeight k n p.1 p.2) 0 z

theorem isProbabilityMeasure_openPinnedLogProfileLaw (k n : ℕ) (z : ℂ) :
    IsProbabilityMeasure (openPinnedLogProfileLaw k n z) :=
  isProbabilityMeasure_normalizedDensityMeasure _ (openPinnedProfilePartition_pos_ne_top k n z).2

theorem measurable_openPinnedLogProfileLaw (k n : ℕ) :
    Measurable (openPinnedLogProfileLaw k n) :=
  measurable_normalizedDensityMeasure (measurable_openRightUnmarkedLogWeight k n) 0

noncomputable def openPinnedLogProfileKernel (k n : ℕ) : Kernel ℂ (Fin n → ℝ) :=
  ⟨openPinnedLogProfileLaw k n,measurable_openPinnedLogProfileLaw k n⟩

theorem lintegral_openLogProfileWeight_eq_partition_mul (k n : ℕ) (z : ℂ)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u,openRightUnmarkedLogWeight k n z u*F u)=
      openPinnedProfilePartition k n z*∫⁻ u,F u ∂openPinnedLogProfileLaw k n z :=
  lintegral_density_eq_partition_mul _ (measurable_openRightUnmarkedLogWeight k n)
    (openPinnedProfilePartition_pos_ne_top k n z).2 hF

theorem lintegral_open_pinnedRight_logProfileLaw (k n : ℕ)
    {F : ℂ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site (k+1) (n+1))),
      F (orderedEigenvalues A j,logMassProfile (pinnedVector i
        (pinnedCoordinates i (indexedRightEigenpair j A)))) ∂openMatrixLaw (k+1) (n+1)) =
      ((k+1)*(n+1):ℕ) * ∫⁻ z, finiteOpenDensity (k+1) (n+1) z *
        ∫⁻ x,F (z,x) ∂openPinnedLogProfileKernel k n z := by
  dsimp only
  rw [lintegral_open_pinnedRight_logProfile k n hF]
  have hPoint (z : ℂ) :
      pinnedChartMassConstantWidth k n*(∫⁻ x, openRightUnmarkedLogWeight k n z x*F (z,x)) =
        (((k+1)*(n+1):ℕ):ℝ≥0∞)* (finiteOpenDensity (k+1) (n+1) z *
          ∫⁻ x,F (z,x) ∂openPinnedLogProfileKernel k n z) := by
    have hFz : Measurable (fun x ↦ F (z,x)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_openLogProfileWeight_eq_partition_mul k n z hFz]
    have hDen := openKacRiceDensity_eq_profilePartition k n z
    rw [openKacRiceDensity_eq_finiteOpenDensity (by omega : 0<k+1) (by omega : 0<n+1)] at hDen
    rw [hDen]
    have hN : ((((k+1)*(n+1):ℕ):ℝ≥0∞))≠0 := by positivity
    have hNt : ((((k+1)*(n+1):ℕ):ℝ≥0∞))≠⊤ := ENNReal.natCast_ne_top _
    change pinnedChartMassConstantWidth k n*(openPinnedProfilePartition k n z*
      (∫⁻ x,F (z,x) ∂openPinnedLogProfileLaw k n z))=_
    simp only [← mul_assoc,ENNReal.mul_inv_cancel hN hNt,one_mul]
    rfl
  have hM : Measurable (fun z ↦ ∫⁻ x, openRightUnmarkedLogWeight k n z x*F (z,x)) :=
    ((measurable_openRightUnmarkedLogWeight k n).mul hF).lintegral_prod_right'
  let : IsMarkovKernel (openPinnedLogProfileKernel k n) :=
    ⟨isProbabilityMeasure_openPinnedLogProfileLaw k n⟩
  have hK : Measurable (fun z ↦ ∫⁻ x,F (z,x) ∂openPinnedLogProfileKernel k n z) :=
    hF.lintegral_kernel_prod_right'
  have hD : Measurable (finiteOpenDensity (k+1) (n+1)) := by
    rw [← openKacRiceDensity_eq_finiteOpenDensity (by omega : 0<k+1) (by omega : 0<n+1) (0,0)]
    exact measurable_openKacRiceDensity (0,0)
  have hI : Measurable (fun z ↦ finiteOpenDensity (k+1) (n+1) z *
      ∫⁻ x,F (z,x) ∂openPinnedLogProfileKernel k n z) := hD.mul hK
  rw [← lintegral_const_mul _ hM, ← lintegral_const_mul _ hI]
  exact lintegral_congr hPoint

end NHBandPoisson
