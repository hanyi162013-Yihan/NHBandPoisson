module

public import NHBandPoisson.MarkedDensitySmoothness
public import NHBandPoisson.JointPinnedAdjugateLines
public import NHBandPoisson.PinnedLineChart
public import NHBandPoisson.GaussianPinnedSpectralRegularity

/-! Bounded marks of the two eigenlines are unchanged by scalar shifts. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def pinnedAdjugateProjector (i : Site W ℓ) (B : BandMatrix W ℓ) : BandMatrix W ℓ :=
  lineProjector (unitLineRepresentative (jointPinnedAdjugateLine B i))

private theorem measurable_pinnedAdjugateProjector (i : Site W ℓ) : Measurable (pinnedAdjugateProjector i) :=
  continuous_lineProjector.measurable.comp
    (measurable_unitLineRepresentative.comp (measurable_jointPinnedAdjugateLine i))

/-- Projectors onto the right and left lines, read from a regular pinned
adjugate of the matrix shifted by the eigenvalue. -/
noncomputable def pinnedAdjugateEigenlinePair (i : Site W ℓ) (B : BandMatrix W ℓ) :
    BandMatrix W ℓ × BandMatrix W ℓ :=
  (pinnedAdjugateProjector i B,pinnedAdjugateProjector i Bᴴ)

theorem measurable_pinnedAdjugateEigenlinePair (i : Site W ℓ) :
    Measurable (pinnedAdjugateEigenlinePair i) :=
  (measurable_pinnedAdjugateProjector i).prodMk
    ((measurable_pinnedAdjugateProjector i).comp continuous_id.matrix_conjTranspose.measurable)

private theorem isRightLineMark_pinnedAdjugateProjector (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hDet : (A-z • 1).det=0) (hPin : (A-z • 1).adjugate i i≠0) :
    IsRightLineMark A z (pinnedAdjugateProjector i (A-z • 1)) := by
  let v := jointPinnedAdjugateLine (A-z • 1) i
  have hv : v≠0 := by
    intro h
    have hI := jointPinnedAdjugateLine_at_pin (A-z • 1) i hPin
    change v i=1 at hI
    simp [h] at hI
  have hKer := mulVec_jointPinnedAdjugateLine (A-z • 1) i hDet
  change (A-z • 1)*ᵥv=0 at hKer
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hKer
  refine ⟨unitLineRepresentative v,totalMass_unitLineRepresentative hv,?_,rfl⟩
  change A *ᵥ unitLineRepresentative v=z • unitLineRepresentative v
  let c : ℂ := (((Real.sqrt (totalMass v))⁻¹:ℝ):ℂ)
  change A *ᵥ (c • v)=z • (c • v)
  rw [Matrix.mulVec_smul,hKer,smul_comm]

theorem isRight_and_left_lineMark_pinnedAdjugateEigenlinePair
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (hDet : (A-z • 1).det=0) (hPin : (A-z • 1).adjugate i i≠0) :
    let P := pinnedAdjugateEigenlinePair i (A-z • 1)
    IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 := by
  intro P
  refine ⟨isRightLineMark_pinnedAdjugateProjector A z i hDet hPin,?_⟩
  have hShift : (A-z • (1:BandMatrix W ℓ))ᴴ=Aᴴ-(conj z) • 1 := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    rfl
  change IsRightLineMark Aᴴ (conj z) (pinnedAdjugateProjector i ((A-z • 1)ᴴ))
  rw [hShift]
  apply isRightLineMark_pinnedAdjugateProjector
  · rw [← hShift,Matrix.det_conjTranspose,hDet,star_zero]
  · rw [← hShift,← Matrix.adjugate_conjTranspose,Matrix.conjTranspose_apply]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hPin

theorem isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (h : (z,A)∈boxSpectralRegularSet W ℓ) :
    let P := pinnedAdjugateEigenlinePair i (A-z • 1)
    IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 := by
  apply isRight_and_left_lineMark_pinnedAdjugateEigenlinePair A z i
  · have hScalar : Matrix.scalar (Site W ℓ) z=z • (1:BandMatrix W ℓ) := by
      ext j k
      by_cases he : j=k
      · subst k
        simp [Matrix.scalar_apply,Matrix.smul_apply]
      · simp [Matrix.scalar_apply,Matrix.smul_apply,Matrix.one_apply,he]
    have hDet : (z • (1:BandMatrix W ℓ)-A).det=0 := by
      rw [← hScalar,← Matrix.eval_charpoly]
      exact h.2.1
    rw [← neg_sub,Matrix.det_neg] at hDet
    exact (mul_eq_zero.mp hDet).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · rw [adjugate_diag_eq_principalMinor_det]
    exact (eval_principalMinor_charpoly_ne_zero_iff A i z).mp (h.2.2 i)

theorem ae_pinnedAdjugateEigenlinePair_ring (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ,∀ j : Fin (Fintype.card (Site W ℓ)),
      let z := orderedEigenvalues A j
      let P := pinnedAdjugateEigenlinePair i (A-z • 1)
      IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 := by
  filter_upwards [ae_charpoly_separable (ℓ:=ℓ) hW,ae_charpoly_coprime_principalMinors hW hℓ] with A hS hC j
  exact isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular A _ i
    (mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j)

theorem ae_pinnedAdjugateEigenlinePair_open (hW : 0<W) (i : Site W ℓ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ,∀ j : Fin (Fintype.card (Site W ℓ)),
      let z := orderedEigenvalues A j
      let P := pinnedAdjugateEigenlinePair i (A-z • 1)
      IsRightLineMark A z P.1 ∧ IsRightLineMark Aᴴ (conj z) P.2 := by
  filter_upwards [ae_openCharpoly_separable (ℓ:=ℓ) hW,ae_openCharpoly_coprime_principalMinors (ℓ:=ℓ) hW]
    with A hS hC j
  exact isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular A _ i
    (mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j)

/-- A bounded measurable function of the two eigenline projectors gives
a smooth marked finite-box density on either geometry. -/
theorem exists_smooth_eigenlineMarkedDensity_ring_open (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ)
    {H : BandMatrix W ℓ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) {M : ℝ≥0∞} (hM : M≠⊤)
    (hBound : ∀ p,H p≤M) :
    let F := shiftedEigenvalueMark (H ∘ pinnedAdjugateEigenlinePair i)
    (∃ f : ℂ → ℝ≥0∞, (∀ z,f z≠⊤) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f z).toReal) ∧
      markedExpectedSpectrum (matrixLaw W ℓ) F=volume.withDensity f) ∧
    (∃ f : ℂ → ℝ≥0∞, (∀ z,f z≠⊤) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (f z).toReal) ∧
      markedExpectedSpectrum (openMatrixLaw W ℓ) F=volume.withDensity f) :=
  exists_smooth_markedDensity_ring_open hW hℓ (hH.comp (measurable_pinnedAdjugateEigenlinePair i))
    hM (fun _ ↦ hBound _)

end NHBandPoisson
