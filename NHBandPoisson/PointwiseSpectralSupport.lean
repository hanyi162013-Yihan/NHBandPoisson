module

public import NHBandPoisson.PointwiseSpectralDisintegration

/-! The diagonal spectral fiber has positive mass at every spectral parameter
and its constrained matrix has a simple prescribed eigenvalue. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ringPinnedDiagonalSlicePartition_pos (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    0<densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOffDiagonal i) z := by
  rw [pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ]
  unfold finiteRingDensity
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (gaussianSpectrumDensity_pos _ hW (by omega) (traceShiftVariance_pos hW (by omega)) z).ne')

theorem openPinnedDiagonalSlicePartition_pos (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    0<densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity assembleOpenOffDiagonal i) z := by
  rw [pinnedDiagonalSlicePartition_eq_openDensity hW hℓ]
  exact finiteOpenDensity_pos hW hℓ z

private theorem pinnedDiagonalFiberMatrix_simpleRoot
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ)
    (p : PinnedDiagonalSample i) (hy : p.1∈pinnedFreeDomain i) (hNZ : pinnedDiagonalSliceDensity O i (z,p)≠0) :
    let A := pinnedDiagonalFiberMatrix O i (z,p)
    A.charpoly.IsRoot z ∧ A.charpoly.derivative.eval z≠0 := by
  intro A
  let x := pinnedDiagonalSpectralParameter i (z,p)
  have hx : x i=z := pinnedSpectralCoordinate_symm_pin i z p.1
  have hdom : x∈pinnedDomain i := by
    change ∀ j,pinnedVector i ((pinnedSpectralCoordinate i).symm (z,p.1)) j≠0
    rw [pinnedVector_symm_spectral_eq_ringFiberVector]
    exact hy
  have hE : A *ᵥ pinnedVector i x=x i • pinnedVector i x :=
    pinnedMatrix_rightEigenpair (O p.2) i hdom
  have hv : pinnedVector i x≠0 := by
    intro he
    have hh := congrFun he i
    simpa only [pinnedVector_at_pin,Pi.zero_apply,one_ne_zero] using hh
  constructor
  · rw [← hx]
    have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin (x i)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hE,hv⟩)
    simpa only [Matrix.charpoly_mulVecLin] using h
  · intro he
    have hdet := norm_det_pinnedResidualJacobian_eq_charpoly_coeff A i x hE
    rw [charpoly_coeff_one_shift,hx,he,norm_zero] at hdet
    change ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*pinnedIntensityWeight (O p.2) i x≠0 at hNZ
    exact hNZ (by simp only [pinnedIntensityWeight, ← show A=pinnedMatrix (O p.2) i x from rfl,
      hdet,zero_pow (by decide : (2:ℕ)≠0),zero_div,ENNReal.ofReal_zero,zero_mul,mul_zero])

theorem ae_pinnedDiagonalMatrixKernel_mem_iff
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (z : ℂ) (hZ : densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0)
    {S : Set (BandMatrix W ℓ)} (hS : MeasurableSet S) :
    (∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z, A∈S) ↔
      ∀ᵐ p ∂pinnedDiagonalSliceSource i, pinnedDiagonalSliceDensity O i (z,p)≠0 →
        pinnedDiagonalFiberMatrix O i (z,p)∈S := by
  let K := pinnedDiagonalSampleKernel O hO i
  let M := pinnedDiagonalFiberMatrix O i
  let D := pinnedDiagonalSliceDensity O i
  let μ := pinnedDiagonalSliceSource i
  let : IsMarkovKernel K := isMarkovKernel_pinnedDiagonalSampleKernel O hO i hTop
  have hM : Measurable M := measurable_pinnedDiagonalFiberMatrix O hO i
  have hD : Measurable (fun p : PinnedDiagonalSample i ↦ D (z,p)) := by
    let T (p : PinnedDiagonalSample i) : ℂ × PinnedDiagonalSample i := (z,p)
    have hT : Measurable T := measurable_const.prodMk measurable_id
    change Measurable (D ∘ T)
    exact (measurable_pinnedDiagonalSliceDensity O hO i).comp hT
  have hE : (∀ᵐ A ∂(Kernel.id ×ₖ K).map M z,A∈S) ↔
      ∀ᵐ p ∂K z,M (z,p)∈S := by
    simp only [ae_iff]
    change (Kernel.id ×ₖ K).map M z Sᶜ=0 ↔ K z (Prod.mk z ⁻¹' (M ⁻¹' Sᶜ))=0
    rw [Kernel.map_apply' _ hM _ hS.compl,Kernel.id_prod_apply' _ _ (hM hS.compl)]
  change (∀ᵐ A ∂(Kernel.id ×ₖ K).map M z,A∈S) ↔ _
  rw [hE]
  change (∀ᵐ p ∂normalizedDensityMeasure μ D (0,0) z,M (z,p)∈S) ↔ _
  rw [normalizedDensityMeasure,ite_eq_right hZ,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (hTop z))]
  exact ae_withDensity_iff hD

set_option maxHeartbeats 1000000 in
theorem ae_pinnedDiagonalMatrixKernel_simpleRoot
    (O : (OffDiagonalEntry W ℓ → ℂ) → BandMatrix W ℓ) (hO : Measurable O) (i : Site W ℓ)
    (hTop : ∀ z,densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠⊤)
    (z : ℂ) (hZ : densityPartition (pinnedDiagonalSliceSource i) (pinnedDiagonalSliceDensity O i) z≠0) :
    ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z, A.charpoly.IsRoot z ∧ A.charpoly.derivative.eval z≠0 := by
  let S : Set (BandMatrix W ℓ) := {A | A.charpoly.IsRoot z ∧ A.charpoly.derivative.eval z≠0}
  have hS : MeasurableSet S := by
    let T (A : BandMatrix W ℓ) : BandMatrix W ℓ × ℂ := (A,z)
    have hT : Continuous T := continuous_id.prodMk continuous_const
    exact (measurableSet_eq_fun (continuous_eval_charpoly_joint.comp hT).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_eval_charpoly_derivative_joint.comp hT).measurable measurable_const).compl
  change ∀ᵐ A ∂pinnedDiagonalMatrixKernel O hO i z,A∈S
  rw [ae_pinnedDiagonalMatrixKernel_mem_iff O hO i hTop z hZ hS]
  have hFree : ∀ᵐ p ∂pinnedDiagonalSliceSource i,p.1∈pinnedFreeDomain i :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_pinnedFreeDomain i))
  filter_upwards [hFree] with p hp hn
  exact pinnedDiagonalFiberMatrix_simpleRoot O i z p hp hn

theorem ae_ringPointwiseSpectralMatrixKernel_simpleRoot
    (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂ringPointwiseSpectralMatrixKernel i z,A.charpoly.IsRoot z ∧ A.charpoly.derivative.eval z≠0 :=
  ae_pinnedDiagonalMatrixKernel_simpleRoot _ _ i (ringPinnedDiagonalSlicePartition_ne_top hW hℓ i) z
    (ringPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'

theorem ae_openPointwiseSpectralMatrixKernel_simpleRoot
    (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) (z : ℂ) :
    ∀ᵐ A ∂openPointwiseSpectralMatrixKernel i z,A.charpoly.IsRoot z ∧ A.charpoly.derivative.eval z≠0 :=
  ae_pinnedDiagonalMatrixKernel_simpleRoot _ _ i (openPinnedDiagonalSlicePartition_ne_top hW hℓ i) z
    (openPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'

end NHBandPoisson
