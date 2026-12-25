module

public import NHBandPoisson.ExpandedQUEPointwise
public import NHBandPoisson.PointwiseSpectralKernelCanonical
public import NHBandPoisson.PointwiseLeftEigenlineMarginal
public import NHBandPoisson.SpectralRowDensitySymmetry

/-! Identification with the version prescribed in Definition 2.1. Conditioning
on the trace gives the same kernel at every energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

set_option maxHeartbeats 1200000 in
theorem expandedQUE_residual_trace (hW : 0<W) (hL : 4≤L) (i : Site W L)
    {F : BandMatrix W L → ℝ≥0∞} (hF : Measurable F) (hB : ∀ X, F X ≤ 1) (z : ℂ) :
    ((W*L:ℕ):ℝ≥0∞) * (finiteRingDensity W L z *
      ∫⁻ X, F (X - z • 1) ∂ringPointwiseSpectralMatrixKernel i z) =
    ∫⁻ X, ∑ j, F (X - orderedEigenvalues X j • 1) *
      circularGaussianDensity (traceShiftVariance W L) (z - orderedEigenvalues X j)
        ∂centeredRingLaw W L := by
  have hL' : 0 < L := by omega
  let N := ((W*L:ℕ):ℝ≥0∞)
  have hN : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN₀ : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hW hL').ne'
  let K := ringPointwiseSpectralMatrixKernel i
  let f (w : ℂ) := N * (finiteRingDensity W L w * ∫⁻ X, F (X-w • 1) ∂K w)
  have hf : Continuous f := (ENNReal.continuous_const_mul hN).comp
    (continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest hW hL i hF hB)
  let H := shiftedEigenvalueMark F
  have hH : Measurable H := measurable_shiftedEigenvalueMark hF
  let ν := markedExpectedSpectrum (centeredRingLaw W L) H
  let _ : IsFiniteMeasure ν := isFiniteMeasure_markedExpectedSpectrum _
    hH ENNReal.one_ne_top (fun _ ↦ hB _)
  let σ := traceShiftVariance W L
  have hσ : 0 < σ := traceShiftVariance_pos hW hL'
  let g := gaussianTranslatedDensity ν σ
  have hg : Continuous g := by
    simpa only [Function.comp_def,ENNReal.ofReal_toReal (gaussianTranslatedDensity_ne_top ν hσ _)]
      using ENNReal.continuous_ofReal.comp (contDiff_gaussianTranslatedDensity_toReal ν hσ).continuous
  have hShift (A : BandMatrix W L) (w t : ℂ) : H (w+t,addScalarMatrix (t,A)) = H (w,A) := by
    simp only [H,shiftedEigenvalueMark,addScalarMatrix,add_smul]
    congr 1
    abel
  have hDensity : markedExpectedSpectrum (matrixLaw W L) H = volume.withDensity g := by
    rw [matrixLaw_eq_map_independentTraceShift hW hL',
      markedExpectedSpectrum_scalarShift_eq_map _ _ hH hShift]
    exact gaussianTranslation_eq_withDensity ν hσ
  have he : f =ᵐ[(volume : Measure ℂ)] g := by
    apply ae_eq_of_lintegral_mul_spectralTest_eq hf.measurable hg.measurable
    intro t ht
    change _ = ∫⁻ z, (g * t) z
    rw [← lintegral_withDensity_eq_lintegral_mul _ hg.measurable ht,← hDensity,
      lintegral_markedExpectedSpectrum _ hH ht]
    let J (p : ℂ × BandMatrix W L) := H p * t p.1
    have hJ : Measurable J := hH.mul (ht.comp measurable_fst)
    have hh := congrArg (N * ·) (lintegral_ringPointwiseSpectralMatrixKernel hW hL i hJ)
    change N * (N⁻¹ * _) = _ at hh
    rw [← mul_assoc,ENNReal.mul_inv_cancel hN₀ hN,one_mul,← lintegral_const_mul' _ _ hN] at hh
    refine Eq.trans ?_ hh.symm
    apply lintegral_congr
    intro w
    have hm : Measurable (fun X ↦ H (w,X)) := hH.comp (measurable_const.prodMk measurable_id)
    dsimp only [J]
    rw [lintegral_mul_const _ hm]
    simp only [f,H,shiftedEigenvalueMark,K,mul_assoc]
  refine (congrFun (Measure.eq_of_ae_eq he hf hg) z).trans ?_
  exact lintegral_markedExpectedSpectrum _ hH
    (show Measurable (fun w ↦ circularGaussianDensity σ (z-w)) from
      (measurable_circularGaussianDensity σ).comp (measurable_const.sub measurable_id))


/-- On a simple spectral slice the two entries of the adjugate mark are
the actual orthogonal eigenline projectors. -/
def expandedQUEProjector (i : Site W L) (left : Bool) (Y : BandMatrix W L) :
    BandMatrix W L :=
  if left then (pinnedAdjugateEigenlinePair i Y).2 else (pinnedAdjugateEigenlinePair i Y).1

theorem expandedQUE_projector_law (m l : ℕ) (hL : 4 ≤ l+1) (left : Bool) (z : ℂ)
    {F : BandMatrix (m+1) (l+1) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (m+1) (l+1) := (0,0)
    (∫⁻ X, F (expandedQUEProjector i left (X-z • 1)) ∂ringPointwiseSpectralMatrixKernel i z) =
      ∫⁻ P, F P ∂expandedQUEKernel (m+1) (l+1) left z := by
  intro i
  let π (p : TwoLineMatrixMark (m+1) (l+1)) := if left then p.1.2 else p.1.1
  let K := ringPointwiseSpectralMatrixKernel i
  let _ := isMarkovKernel_ringPointwiseSpectralMatrixKernel (Nat.succ_pos m) hL i
  have hπ : Measurable π := by
    cases left
    · exact measurable_fst.fst
    · exact measurable_fst.snd
  have hEq : (spectralEigenlineMatrixKernel K i).map π = expandedQUEKernel (m+1) (l+1) left := by
    cases left
    · exact ringPointwiseJoint_rightMarginal m l hL
    · exact ringPointwiseJoint_leftMarginal m l hL
  rw [← hEq,Kernel.lintegral_map _ hπ _ hF]
  exact lintegral_spectralEigenlineMatrixKernel K i z
    (show Measurable (fun p : ℂ × TwoLineMatrixMark (m+1) (l+1) ↦ F (π p.2)) from
      hF.comp (hπ.comp measurable_snd))

/-- The scalar trace-shift formula of Definition 2.1, at every prescribed z
and on either side, for every measurable projector mark valued in [0,1]. -/
theorem expandedQUE_trace_formula (hW : 0<W) (hL : 4≤L) (left : Bool) (z : ℂ)
    {F : BandMatrix W L → ℝ≥0∞} (hF : Measurable F) (hB : ∀ P, F P ≤ 1) :
    let i : Site W L := (⟨0,by omega⟩,⟨0,hW⟩)
    ((W*L:ℕ):ℝ≥0∞) * (finiteRingDensity W L z *
      ∫⁻ P, F P ∂expandedQUEKernel W L left z) =
    ∫⁻ X, ∑ j, F (expandedQUEProjector i left (X - orderedEigenvalues X j • 1)) *
      circularGaussianDensity (traceShiftVariance W L) (z - orderedEigenvalues X j)
        ∂centeredRingLaw W L := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ W from hW)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
  intro i
  have hm : Measurable (expandedQUEProjector i left) := by
    cases left
    · exact (measurable_pinnedAdjugateEigenlinePair i).fst
    · exact (measurable_pinnedAdjugateEigenlinePair i).snd
  rw [← expandedQUE_projector_law m l hL left z hF]
  exact expandedQUE_residual_trace hW hL i (hF.comp hm) (fun _ ↦ hB _) z


theorem expandedQUE_centered_regular (hW : 0 < W) (hL : 4 ≤ L) :
    ∀ᵐ X ∂centeredRingLaw W L, ∀ j, (orderedEigenvalues X j, X) ∈ boxSpectralRegularSet W L := by
  have h : ∀ᵐ X ∂matrixLaw W L, ∀ j, (orderedEigenvalues X j,X) ∈ boxSpectralRegularSet W L := by
    filter_upwards [ae_charpoly_separable hW,ae_charpoly_coprime_principalMinors hW hL] with X hX hY
    exact mem_boxSpectralRegularSet_orderedEigenvalues X hX hY
  rw [matrixLaw_eq_map_independentTraceShift hW (by omega)] at h
  have hProd := ae_of_ae_map (continuous_addScalarMatrix W L).measurable.aemeasurable h
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod hProd).exists
  filter_upwards [ht] with X hX j
  let z := orderedEigenvalues X j
  have hRoot : z + t ∈ (X + t • 1).charpoly.roots := by
    rw [roots_charpoly_add_scalar]
    exact Multiset.mem_map.mpr ⟨z,(mem_roots_iff_exists_orderedEigenvalues X z).mpr ⟨j,rfl⟩,rfl⟩
  obtain ⟨k,hk⟩ := (mem_roots_iff_exists_orderedEigenvalues _ _).mp hRoot
  have hE : (orderedEigenvalues (X+t • 1) k,X+t • 1) ∈ boxSpectralRegularSet W L := hX k
  rw [hk,mem_boxSpectralRegularSet_shift_iff,add_smul,
    show X+t • 1 - (z • 1 + t • 1) = X - z • 1 by abel] at hE
  exact (mem_boxSpectralRegularSet_shift_iff X z).mpr hE

theorem expandedQUE_centered_projectors (hW : 0<W) (hL : 4≤L) (i : Site W L) :
    ∀ᵐ X ∂centeredRingLaw W L, ∀ j, ∀ left : Bool,
      let z := orderedEigenvalues X j
      ∃ v, totalMass v = 1 ∧ (if left then LeftEigenpair X z v else RightEigenpair X z v) ∧
        expandedQUEProjector i left (X - z • 1) = lineProjector v := by
  filter_upwards [expandedQUE_centered_regular hW hL] with X hX j left
  have h := isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular X _ i (hX j)
  cases left
  · exact h.1
  · exact h.2

end NHBandPoisson
