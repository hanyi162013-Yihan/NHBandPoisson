module

public import NHBandPoisson.PointwiseJointEigenpairIntensity
public import NHBandPoisson.WeightedDensityContinuity

/-! The diagonal chart law is independent of the site chosen to pin the
right eigenvector, at every prescribed eigenvalue. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_pinnedDiagonalSliceDensity (hW : 0<W) (hℓ : 0<ℓ)
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ) (p : PinnedDiagonalSample i) :
    Continuous (fun z ↦ pinnedDiagonalSliceDensity O i (z,p)) := by
  let J := pinnedDiagonalSliceJacobianFactor O i p
  let v := ringFiberVector i p.1
  let c (j : Site W ℓ) := ((O p.2)*ᵥv) j/v j
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  have hσ : 0<σ := by positivity
  have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
  have hJ : J≠⊤ := by
    unfold J pinnedDiagonalSliceJacobianFactor
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) ENNReal.ofReal_ne_top
  have hG : Continuous (fun z ↦ ∏ j,circularGaussianDensityReal σ (z-c j)) :=
    continuous_finsetProd _ fun j _ ↦ (continuous_circularGaussianDensityReal σ).comp
      (continuous_id.sub continuous_const)
  have hE (z : ℂ) : pinnedDiagonalSliceDensity O i (z,p)=
      J*ENNReal.ofReal (∏ j,circularGaussianDensityReal σ (z-c j)) := by
    rw [pinnedDiagonalSliceDensity_eq_factor]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ circularGaussianDensityReal_nonneg _ _)]
    unfold diagonalDensity
    apply Finset.prod_congr rfl
    intro j _
    rw [pinnedDiagonal_at_spectralSample]
    exact circularGaussianDensity_eq_ofReal hσ _
  simp_rw [hE]
  exact (ENNReal.continuous_const_mul hJ).comp (ENNReal.continuous_ofReal.comp hG)

theorem continuous_pinnedDiagonalMatrixKernel_weightedShiftTest
    (hW : 0<W) (hℓ : 0<ℓ)
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (hMass : Continuous (densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i)))
    {F : BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) (hBound : ∀ A,F A≤1) :
    Continuous (fun z ↦ densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z*
      ∫⁻ A,F (A-z • 1) ∂pinnedDiagonalMatrixKernel O hO i z) := by
  let μ := pinnedDiagonalSliceSource i
  let D := pinnedDiagonalSliceDensity O i
  let K := pinnedDiagonalMatrixKernel O hO i
  let M := pinnedDiagonalFiberMatrix O i
  let H (p : ℂ × BandMatrix W ℓ) := F (p.2-p.1 • 1)
  let G (p : PinnedDiagonalSample i) := F (M (0,p))
  have hH : Measurable H := hF.comp
    (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable
  have hG : Measurable G := hF.comp
    ((measurable_pinnedDiagonalFiberMatrix O hO i).comp (measurable_const.prodMk measurable_id))
  have hD (z : ℂ) : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)) := by
    let T (p : PinnedDiagonalSample i) : ℂ × PinnedDiagonalSample i := (z,p)
    have hT : Measurable T := measurable_const.prodMk measurable_id
    change Measurable (D ∘ T)
    exact (measurable_pinnedDiagonalSliceDensity O hO i).comp hT
  have hE (z : ℂ) : densityPartition μ D z*(∫⁻ A,F (A-z • 1) ∂K z)=
      ∫⁻ p,D (z,p)*G p ∂μ := by
    change densityPartition μ D z*(∫⁻ A,H (z,A) ∂K z)=_
    rw [← lintegral_pinnedDiagonalMatrixKernel O hO i hTop z hH]
    apply lintegral_congr
    intro p
    change D (z,p)*F (M (z,p)-z • 1)=D (z,p)*F (M (0,p))
    rw [pinnedDiagonalFiberMatrix_sub_smul O i z p]
  change Continuous (fun z ↦ densityPartition μ D z*(∫⁻ A,F (A-z • 1) ∂K z))
  simp_rw [hE]
  exact continuous_lintegral_density_mul_of_le_one μ hD (continuous_pinnedDiagonalSliceDensity hW hℓ O i)
    hMass hTop hG (fun p ↦ hBound (M (0,p)))

theorem spectralMatrixKernel_eq_of_continuousShiftTest
    {K L : Kernel ℂ (BandMatrix W ℓ)} {d : ℂ → ℝ≥0∞}
    (hPos : ∀ z,d z≠0) (hTop : ∀ z,d z≠⊤)
    (hK : ∀ {F : BandMatrix W ℓ → ℝ≥0∞}, Measurable F → (∀ A,F A≤1) →
      Continuous (fun z ↦ d z*(∫⁻ A,F (A-z • 1) ∂K z)))
    (hL : ∀ {F : BandMatrix W ℓ → ℝ≥0∞}, Measurable F → (∀ A,F A≤1) →
      Continuous (fun z ↦ d z*(∫⁻ A,F (A-z • 1) ∂L z)))
    (hAE : K=ᵐ[(volume : Measure ℂ)] L) : K=L := by
  ext z S hS
  let T (A : BandMatrix W ℓ) := A+z • 1
  let V := T ⁻¹' S
  let F : BandMatrix W ℓ → ℝ≥0∞ := V.indicator 1
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  have hF : Measurable F := measurable_const.indicator (hT hS)
  have hBound (A : BandMatrix W ℓ) : F A≤1 := by
    by_cases hA : A∈V <;> simp [F,hA]
  have hEq : (fun w ↦ d w*(∫⁻ A,F (A-w • 1) ∂K w))=ᵐ[(volume : Measure ℂ)]
      (fun w ↦ d w*(∫⁻ A,F (A-w • 1) ∂L w)) :=
    hAE.mono fun w hw ↦ by
      change d w*(∫⁻ A,F (A-w • 1) ∂K w)=d w*(∫⁻ A,F (A-w • 1) ∂L w)
      rw [show K w=L w from hw]
  have h := congrFun (Measure.eq_of_ae_eq hEq (hK hF hBound) (hL hF hBound)) z
  have hFz (A : BandMatrix W ℓ) : F (A-z • 1)=S.indicator 1 A := by
    have he : T (A-z • 1)=A := sub_add_cancel ..
    by_cases hA : A∈S
    · have hV : A-z • 1∈V := show T (A-z • 1)∈S by rwa [he]
      rw [show F (A-z • 1)=1 from Set.indicator_of_mem hV _,Set.indicator_of_mem hA]
      rfl
    · have hV : A-z • 1∉V := show T (A-z • 1)∉S by rwa [he]
      rw [show F (A-z • 1)=0 from Set.indicator_of_notMem hV _,Set.indicator_of_notMem hA]
  simp_rw [hFz,lintegral_indicator_one hS] at h
  exact (ENNReal.mul_right_inj (hPos z) (hTop z)).mp h

theorem continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest
    (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) {F : BandMatrix W ℓ → ℝ≥0∞}
    (hF : Measurable F) (hBound : ∀ A,F A≤1) :
    Continuous (fun z ↦ finiteRingDensity W ℓ z*(∫⁻ A,F (A-z • 1) ∂ringPointwiseSpectralMatrixKernel i z)) := by
  have hL : 0<ℓ := by omega
  have hD : Continuous (finiteRingDensity W ℓ) := by
    simpa only [Function.comp_def,ENNReal.ofReal_toReal (finiteRingDensity_ne_top hW hL _)] using
      ENNReal.continuous_ofReal.comp (contDiff_finiteRingDensity_toReal hW hL).continuous
  have hP : densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOffDiagonal i)=
      finiteRingDensity W ℓ := funext (pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i)
  have hC := continuous_pinnedDiagonalMatrixKernel_weightedShiftTest hW hL _
    (continuous_assembleOffDiagonal W ℓ).measurable i (ringPinnedDiagonalSlicePartition_ne_top hW hℓ i)
    (hP.symm ▸ hD) hF hBound
  simpa only [pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i,ringPointwiseSpectralMatrixKernel] using hC

theorem continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest
    (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) {F : BandMatrix W ℓ → ℝ≥0∞}
    (hF : Measurable F) (hBound : ∀ A,F A≤1) :
    Continuous (fun z ↦ finiteOpenDensity W ℓ z*(∫⁻ A,F (A-z • 1) ∂openPointwiseSpectralMatrixKernel i z)) := by
  have hD : Continuous (finiteOpenDensity W ℓ) := by
    simpa only [Function.comp_def,ENNReal.ofReal_toReal (finiteOpenDensity_ne_top hW hℓ _)] using
      ENNReal.continuous_ofReal.comp (contDiff_finiteOpenDensity_toReal hW hℓ).continuous
  have hP : densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOpenOffDiagonal i)=
      finiteOpenDensity W ℓ := funext (pinnedDiagonalSlicePartition_eq_openDensity hW hℓ i)
  have hC := continuous_pinnedDiagonalMatrixKernel_weightedShiftTest hW hℓ _
    (continuous_assembleOpenOffDiagonal W ℓ).measurable i (openPinnedDiagonalSlicePartition_ne_top hW hℓ i)
    (hP.symm ▸ hD) hF hBound
  simpa only [pinnedDiagonalSlicePartition_eq_openDensity hW hℓ i,openPointwiseSpectralMatrixKernel] using hC

theorem ringPointwiseSpectralMatrixKernel_eq (hW : 0<W) (hℓ : 4≤ℓ) (i j : Site W ℓ) :
    ringPointwiseSpectralMatrixKernel i=ringPointwiseSpectralMatrixKernel j := by
  refine spectralMatrixKernel_eq_of_continuousShiftTest (d:=finiteRingDensity W ℓ)
    (fun z ↦ ?_) (finiteRingDensity_ne_top hW (by omega))
    (continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i)
    (continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ j) ?_
  · rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i]
    exact (ringPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'
  · exact (ae_ringPointwiseSpectralMatrixKernel_eq hW hℓ i).trans
      (ae_ringPointwiseSpectralMatrixKernel_eq hW hℓ j).symm

theorem openPointwiseSpectralMatrixKernel_eq (hW : 0<W) (hℓ : 0<ℓ) (i j : Site W ℓ) :
    openPointwiseSpectralMatrixKernel i=openPointwiseSpectralMatrixKernel j :=
  spectralMatrixKernel_eq_of_continuousShiftTest (d:=finiteOpenDensity W ℓ)
    (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne') (finiteOpenDensity_ne_top hW hℓ)
    (continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i)
    (continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ j)
    ((ae_openPointwiseSpectralMatrixKernel_eq hW hℓ i).trans (ae_openPointwiseSpectralMatrixKernel_eq hW hℓ j).symm)

end NHBandPoisson
