module

public import NHBandPoisson.RingWindowMarkProbability
public import NHBandPoisson.PeriodicCenteredEigenlineLaw
public import NHBandPoisson.PeriodicEigenlineBlockMass

/-! Cyclic block shifts preserve the window-restricted expected
eigenpair distribution and rotate its full block-mass vector. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L : ℕ}

def reindexRingEigenpairMark (e : Site W L ≃ Site W L) (p : EigenpairMark W L) :
    EigenpairMark W L := (p.1,p.2.submatrix e e)

theorem measurable_reindexRingEigenpairMark (e : Site W L ≃ Site W L) :
    Measurable (reindexRingEigenpairMark e) :=
  measurable_fst.prodMk ((continuous_id.matrix_submatrix e e).measurable.comp measurable_snd)

theorem indexedRightEigenpair_reindex (e : Site W L ≃ Site W L)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    indexedRightEigenpair j (A.submatrix e e) = reindexRingEigenpairMark e (indexedRightEigenpair j A) := by
  apply Prod.ext
  · exact congrFun (orderedEigenvalues_eq_of_charpoly_eq (charpoly_submatrix_siteEquiv A e)) j
  · exact orderedRightLine_submatrix_siteEquiv A e j

theorem indexedLeftEigenpair_reindex (e : Site W L ≃ Site W L)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    indexedLeftEigenpair j (A.submatrix e e) = reindexRingEigenpairMark e (indexedLeftEigenpair j A) := by
  unfold indexedLeftEigenpair
  rw [Matrix.conjTranspose_submatrix,indexedRightEigenpair_reindex]
  rfl

theorem orientedRingEigenpairCountingMeasure_map_reindex (e : Site W L ≃ Site W L)
    (hT : MeasurePreserving (fun A : BandMatrix W L ↦ A.submatrix e e) (matrixLaw W L) (matrixLaw W L))
    (left : Bool) :
    (orientedRingEigenpairCountingMeasure W L left).map (reindexRingEigenpairMark e) =
      orientedRingEigenpairCountingMeasure W L left := by
  let J := Fin (Fintype.card (Site W L))
  let F (j : J) := if left then indexedLeftEigenpair j else indexedRightEigenpair j
  let T (A : BandMatrix W L) := A.submatrix e e
  let R := reindexRingEigenpairMark e
  have hR : Measurable R := measurable_reindexRingEigenpairMark e
  have hF (j : J) : Measurable (F j) := by
    cases left
    · exact measurable_indexedRightEigenpair j
    · exact measurable_indexedLeftEigenpair j
  have hEq (j : J) : R ∘ F j = F j ∘ T := by
    funext A
    cases left
    · exact (indexedRightEigenpair_reindex e j A).symm
    · exact (indexedLeftEigenpair_reindex e j A).symm
  have hCount : orientedRingEigenpairCountingMeasure W L left = ∑ j, (matrixLaw W L).map (F j) := by
    cases left <;> rfl
  rw [hCount,Measure.map_finset_sum' hR.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_map hR (hF j),hEq j,← Measure.map_map (hF j) hT.measurable,hT.map_eq]

theorem ringWindowMarkIntensity_comp_reindex_eq {Y : Type*} [MeasurableSpace Y]
    (e : Site W L ≃ Site W L)
    (hT : MeasurePreserving (fun A : BandMatrix W L ↦ A.submatrix e e) (matrixLaw W L) (matrixLaw W L))
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    {F : BandMatrix W L → Y} (hF : Measurable F) :
    ringWindowMarkIntensity left U (F ∘ (fun A ↦ A.submatrix e e)) =
      ringWindowMarkIntensity left U F := by
  let R := reindexRingEigenpairMark e
  let μ := orientedRingEigenpairCountingMeasure W L left
  ext S hS
  rw [ringWindowMarkIntensity_apply left (hF.comp hT.measurable) hS,
    ringWindowMarkIntensity_apply left hF hS]
  have hSet : R ⁻¹' (U ×ˢ (F ⁻¹' S)) = U ×ˢ ((F ∘ (fun A ↦ A.submatrix e e)) ⁻¹' S) := by
    ext p
    rfl
  rw [← hSet,← Measure.map_apply (measurable_reindexRingEigenpairMark e) (hU.prod (hF hS)),
    orientedRingEigenpairCountingMeasure_map_reindex e hT]

def rotateRingEigenpairMark [NeZero L] (a : Fin L) (p : EigenpairMark W L) : EigenpairMark W L :=
  reindexRingEigenpairMark (ringBlockRotation W a) p

theorem measurable_rotateRingEigenpairMark [NeZero L] (a : Fin L) :
    Measurable (rotateRingEigenpairMark (W := W) a) :=
  measurable_reindexRingEigenpairMark (ringBlockRotation W a)

theorem indexedRightEigenpair_rotateRingBlocks [NeZero L] (a : Fin L)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    indexedRightEigenpair j (rotateRingBlocks a A) =
      rotateRingEigenpairMark a (indexedRightEigenpair j A) :=
  indexedRightEigenpair_reindex (ringBlockRotation W a) j A

theorem indexedLeftEigenpair_rotateRingBlocks [NeZero L] (a : Fin L)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    indexedLeftEigenpair j (rotateRingBlocks a A) =
      rotateRingEigenpairMark a (indexedLeftEigenpair j A) :=
  indexedLeftEigenpair_reindex (ringBlockRotation W a) j A

theorem orientedRingEigenpairCountingMeasure_map_rotate [NeZero L] (a : Fin L) (left : Bool) :
    (orientedRingEigenpairCountingMeasure W L left).map (rotateRingEigenpairMark a) =
      orientedRingEigenpairCountingMeasure W L left :=
  orientedRingEigenpairCountingMeasure_map_reindex (ringBlockRotation W a)
    (measurePreserving_rotateRingBlocks a) left

theorem ringWindowMarkIntensity_comp_rotate_eq {Y : Type*} [MeasurableSpace Y] [NeZero L]
    (a : Fin L) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    {F : BandMatrix W L → Y} (hF : Measurable F) :
    ringWindowMarkIntensity left U (F ∘ rotateRingBlocks a) =
      ringWindowMarkIntensity left U F :=
  ringWindowMarkIntensity_comp_reindex_eq (ringBlockRotation W a)
    (measurePreserving_rotateRingBlocks a) left hU hF

def cyclicBlockMassShift [NeZero L] (a : Fin L) (x : Fin L → ℝ) : Fin L → ℝ :=
  fun b ↦ x (b+a)

theorem measurable_cyclicBlockMassShift [NeZero L] (a : Fin L) :
    Measurable (cyclicBlockMassShift a) :=
  measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (b+a)

def scaledPhysicalBlockMass (P : BandMatrix W L) : Fin L → ℝ :=
  fun j ↦ (L:ℝ)*markedBlockMass P j

theorem measurable_scaledPhysicalBlockMass (W L : ℕ) :
    Measurable (scaledPhysicalBlockMass (W := W) (L := L)) :=
  measurable_pi_iff.mpr fun j ↦ (continuous_markedBlockMass j).measurable.const_mul _

def ringWindowPhysicalBlockMassProbability (W L : ℕ) (left : Bool) (U : Set ℂ) :
    ProbabilityMeasure (Fin L → ℝ) :=
  ringWindowMarkProbability 0 left U (scaledPhysicalBlockMass (W := W))

theorem ringWindowPhysicalBlockMassProbability_map_shift [NeZero L] (a : Fin L)
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) :
    (ringWindowPhysicalBlockMassProbability W L left U).map (cyclicBlockMassShift a) =
      ringWindowPhysicalBlockMassProbability W L left U := by
  unfold ringWindowPhysicalBlockMassProbability
  rw [ringWindowMarkProbability_map _ _ _ (measurable_scaledPhysicalBlockMass W L)
    (measurable_cyclicBlockMassShift a)]
  have hF : cyclicBlockMassShift a ∘ scaledPhysicalBlockMass (W := W) =
      scaledPhysicalBlockMass ∘ rotateRingBlocks a := by
    funext P b
    exact congrArg ((L:ℝ)*·) (markedBlockMass_ringBlockRotation P a b).symm
  rw [hF]
  apply ProbabilityMeasure.toMeasure_injective
  change normalizeMeasureOr (Measure.dirac (0:Fin L → ℝ)) _ =
    normalizeMeasureOr (Measure.dirac (0:Fin L → ℝ)) _
  rw [ringWindowMarkIntensity_comp_rotate_eq a left hU (measurable_scaledPhysicalBlockMass W L)]

end NHBandPoisson
