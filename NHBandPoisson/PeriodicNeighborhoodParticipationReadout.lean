module

public import NHBandPoisson.PeriodicAnchorNeighborhoodDirections
public import NHBandPoisson.EigenlineParticipationJointCLT
public import NHBandPoisson.WeightedParticipationFamilyLimits

/-! Participation marks using the actual block masses and coordinate
shares in a neighborhood of each sampled maximizing block. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def fullRankSelectedEigenpair (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (p : FullAnchorInput W L) (i : Fin k) : EigenpairMark W L :=
  indexedOrientedEigenpair (left i) (periodicRadialRankLineIndex (left i) s z (r i) p.1) p.1

theorem measurable_fullRankSelectedEigenpair (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (i : Fin k) : Measurable (fun p : FullAnchorInput W L ↦ fullRankSelectedEigenpair left s z r p i) :=
  (measurable_selectedReadout (measurable_periodicRadialRankLineIndex (left i) s z (r i))
    (measurable_indexedOrientedEigenpair (left i))).comp measurable_fst

theorem fullRankSelectedEigenpair_blockMass_unitary (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) (i : Fin k) (b : Fin L) :
    markedBlockMass (fullRankSelectedEigenpair left s z r (unitaryFamilyAnchorInput U p) i).2 b =
      markedBlockMass (fullRankSelectedEigenpair left s z r p i).2 b := by
  let j := periodicRadialRankLineIndex (left i) s z (r i) p.1
  change markedBlockMass (indexedOrientedEigenpair (left i)
    (periodicRadialRankLineIndex (left i) s z (r i) (unitaryBlockConjugation U p.1))
    (unitaryBlockConjugation U p.1)).2 b = _
  rw [periodicRadialRankLineIndex_unitaryBlockConjugation]
  change markedBlockMass (indexedOrientedEigenpair (left i) j (unitaryBlockConjugation U p.1)).2 b =
    markedBlockMass (indexedOrientedEigenpair (left i) j p.1).2 b
  cases h : left i
  · exact orderedRightLine_blockMass_unitaryBlockConjugation U p.1 j b
  · change markedBlockMass (orderedRightLine ((unitaryBlockConjugation U p.1)ᴴ) j) b =
      markedBlockMass (orderedRightLine p.1ᴴ j) b
    rw [adjoint_unitaryBlockConjugation]
    exact orderedRightLine_blockMass_unitaryBlockConjugation U p.1ᴴ j b

def fullRankNeighborhoodMasses (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (radius : ℕ) (p : FullAnchorInput W L) (i : Fin k) (j : Fin (2 * radius + 1)) : ℝ :=
  markedBlockMass (fullRankSelectedEigenpair left s z r p i).2
    (anchorNeighborhoodBlocks radius (readFullRankAnchorSubfamily left s z r p).2 (i, j))

theorem measurable_fullRankNeighborhoodMasses (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (radius : ℕ) : Measurable (fullRankNeighborhoodMasses left s z r radius) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hA : Measurable (fun a : Fin k → Fin L ↦ anchorNeighborhoodBlocks radius a (i, j)) :=
    Measurable.of_discrete
  have hB : Measurable (fun p : FullAnchorInput W L ↦
      anchorNeighborhoodBlocks radius (readFullRankAnchorSubfamily left s z r p).2 (i, j)) :=
    hA.comp (measurable_snd.comp (measurable_readFullRankAnchorSubfamily left s z r))
  exact measurable_selectedReadout hB fun b ↦ (continuous_markedBlockMass b).measurable.comp
    (measurable_snd.comp (measurable_fullRankSelectedEigenpair left s z r i))

theorem fullRankNeighborhoodMasses_unitary (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (radius : ℕ) (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) :
    fullRankNeighborhoodMasses left s z r radius (unitaryFamilyAnchorInput U p) =
      fullRankNeighborhoodMasses left s z r radius p := by
  funext i j
  unfold fullRankNeighborhoodMasses
  rw [readFullRankAnchorSubfamily_unitary]
  exact fullRankSelectedEigenpair_blockMass_unitary left s z r U p i _

theorem ae_fullRankNeighborhoodMasses_pos (hW : 0 < W) (hL : 4 ≤ L)
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) (radius : ℕ) :
    ∀ᵐ p ∂fullOrientedLineAnchorLaw W L,
      ∀ i j, 0 < fullRankNeighborhoodMasses left s z r radius p i j := by
  have h := ae_familyLineAnchorLaw_has_positiveBlockVectors hW hL
    (fun j : OrientedLineLabels W L ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  filter_upwards [h] with p hp
  intro i j
  let q : OrientedLineLabels W L := (left i, periodicRadialRankLineIndex (left i) s z (r i) p.1)
  obtain ⟨v, hv, hMass⟩ := hp q
  unfold fullRankNeighborhoodMasses fullRankSelectedEigenpair
  change 0 < markedBlockMass (indexedOrientedEigenpair q.1 q.2 p.1).2 _
  rw [hv, markedBlockMass_lineProjector]
  exact hMass _

def periodicRankNeighborhoodParticipationObservation [NeZero (Fintype.card (Site (W + 1) L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L)))
    (radius : ℕ) (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (Fin k → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p,
    fun i ↦ weightedProductSum (unitSquaredMassWeights (fullRankNeighborhoodMasses left s z r radius p i))
      (centeredSphericalParticipation W) (fun j ↦ fullRankNeighborhoodShares left s z r radius p (i, j)))

theorem measurable_periodicRankNeighborhoodParticipationObservation [NeZero (Fintype.card (Site (W + 1) L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site (W + 1) L))) (radius : ℕ) :
    Measurable (periodicRankNeighborhoodParticipationObservation left s z r radius) := by
  unfold periodicRankNeighborhoodParticipationObservation
  apply (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  have hM := (measurable_pi_apply i).comp (measurable_fullRankNeighborhoodMasses left s z r radius)
  have hU := (measurable_pi_apply (i, j)).comp (measurable_fullRankNeighborhoodShares left s z r radius)
  exact ((measurable_pi_apply j).comp (measurable_unitSquaredMassWeights.comp hM)).mul
    ((measurable_centeredSphericalParticipation W).comp hU)

end NHBandPoisson
