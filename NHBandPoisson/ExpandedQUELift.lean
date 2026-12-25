module

public import NHBandPoisson.ExpandedQUETrace
public import NHBandPoisson.ExpandedQUEMoment
public import NHBandPoisson.ExpandedQUEVector

/-! The projector observables in (1.4) are precisely the vector observables
for any choice of global phase. Each conditional law admits a unit-vector lift. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {W L : ℕ}

theorem expandedQUE_unit_lift (hW : 0 < W) (hL : 4 ≤ L) (left : Bool) (z : ℂ) :
    ∃ Q : Measure (BandVector W L), IsProbabilityMeasure Q ∧
      (∀ᵐ v ∂Q, totalMass v = 1) ∧ Q.map lineProjector = expandedQUEKernel W L left z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ W from hW)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
  let i : Site (m+1) (l+1) := (0,0)
  let X := BandMatrix (m+1) (l+1)
  let T (Y : X) := if left then Yᴴ else Y
  let U (Y : X) := unitLineRepresentative (jointPinnedAdjugateLine (T (Y-z • 1)) i)
  have ht : Measurable T := by
    cases left
    · exact measurable_id
    · exact continuous_id.matrix_conjTranspose.measurable
  have hu : Measurable U := measurable_unitLineRepresentative.comp
    ((measurable_jointPinnedAdjugateLine i).comp (ht.comp (measurable_id.sub measurable_const)))
  have hproj (Y : X) : lineProjector (U Y) = expandedQUEProjector i left (Y-z • 1) := by
    cases left <;> rfl
  let μ := ringPointwiseSpectralMatrixKernel i z
  let _ := isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hL i
  refine ⟨μ.map U,(Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance,?_,?_⟩
  · apply (ae_map_iff hu.aemeasurable
      (measurableSet_eq_fun continuous_totalMass.measurable measurable_const)).mpr
    filter_upwards [ae_ringPointwiseSpectralMatrixKernel_regular hW hL i z] with Y hY
    have h := isRight_and_left_lineMark_pinnedAdjugateEigenlinePair_of_regular Y z i hY
    have hExists : ∃ v, totalMass v = 1 ∧ lineProjector (U Y) = lineProjector v := by
      rw [hproj]
      cases left
      · obtain ⟨v,hv,_,he⟩ := h.1
        exact ⟨v,hv,he⟩
      · obtain ⟨v,hv,_,he⟩ := h.2
        exact ⟨v,hv,he⟩
    obtain ⟨v,hv,hEq⟩ := hExists
    have hm (w : BandVector (m+1) (l+1)) :
        totalMass w = ∑ b, markedBlockMass (lineProjector w) b := by
      simp only [totalMass,markedBlockMass_lineProjector]
    exact (hm (U Y)).trans (by rw [hEq,← hm,hv])
  · apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf continuous_lineProjector.measurable,
      lintegral_map (show Measurable (fun v ↦ f (lineProjector v)) from
        hf.comp continuous_lineProjector.measurable) hu]
    simp_rw [hproj]
    exact expandedQUE_projector_law m l hL left z hf

theorem expandedQUEErrorLp_unit (p : ℝ≥0∞) {A : BandMatrix W L} (hA : A.IsHermitian)
    (Q : Measure (BandVector W L)) :
    expandedQUEErrorLp p A (Q.map lineProjector) =
      eLpNorm relativeBlockError p Q + eLpNorm (expandedQUEForm A) p Q := by
  let G (P : BandMatrix W L) := ginibreEigenlineHermitianForm A P - A.trace.re / ((W*L:ℕ):ℝ)
  have hg : Measurable G := (continuous_ginibreEigenlineHermitianForm A).measurable.sub_const _
  have hF : Measurable (expandedQUEForm A) := by
    unfold expandedQUEForm dotProduct mulVec
    fun_prop
  have hm : ginibreEigenlineBlockMassDeviation ∘ (lineProjector (W:=W) (ℓ:=L)) =
      relativeBlockError := by
    funext v
    simp only [Function.comp_apply,ginibreEigenlineBlockMassDeviation,markedBlockMass_lineProjector,
      relativeBlockError]
  change eLpNorm _ _ _ + eLpNorm G p _ = _
  rw [eLpNorm_map_measure measurable_ginibreEigenlineBlockMassDeviation.aestronglyMeasurable
      continuous_lineProjector.measurable.aemeasurable,hm,
    eLpNorm_map_measure hg.aestronglyMeasurable continuous_lineProjector.measurable.aemeasurable]
  refine congrArg (_ + ·) (eLpNorm_congr_norm_ae
    (hg.comp continuous_lineProjector.measurable).aestronglyMeasurable hF.aestronglyMeasurable ?_)
  exact ae_of_all _ fun v ↦ by
    simp only [Function.comp_apply,G,ginibreEigenlineHermitianForm_lineProjector,
      Real.norm_eq_abs,norm_expandedQUEForm hA]

end NHBandPoisson
