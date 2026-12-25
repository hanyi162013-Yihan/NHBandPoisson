module

public import NHBandPoisson.PeriodicSampledAnchorVagueObservation
public import NHBandPoisson.PeriodicFamilyCenteredLaw

/-! Reindexing the full anchor assignment by radial rank gives
exactly the corresponding ranked family sampling law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem familyLineAnchorLaw_apply_integral {I : Type*} [Fintype I]
    (left : I → Bool) {select : I → BandMatrix W L → Index} (hSelect : ∀ i, Measurable (select i))
    {U : Set (BandMatrix W L × (I → Fin L))} (hU : MeasurableSet U) :
    familyLineAnchorLaw left select U =
      ∫⁻ A, ∑ a : I → Fin L, if (A, a) ∈ U then familyLineAnchorWeight left select A a else 0 ∂matrixLaw W L := by
  rw [familyLineAnchorLaw, Measure.sum_apply _ hU, tsum_fintype]
  let F (a : I → Fin L) (A : BandMatrix W L) :=
    if (A, a) ∈ U then familyLineAnchorWeight left select A a else 0
  have hA (a : I → Fin L) : Measurable (fun A : BandMatrix W L ↦ (A, a)) := measurable_id.prodMk measurable_const
  have hF (a : I → Fin L) : Measurable (F a) :=
    (measurable_familyLineAnchorWeight left hSelect a).ite (hA a hU) measurable_const
  have hTerm (a : I → Fin L) :
      (((matrixLaw W L).withDensity (fun A ↦ familyLineAnchorWeight left select A a)).map
        (fun A ↦ (A, a))) U = ∫⁻ A, F a A ∂matrixLaw W L := by
    rw [Measure.map_apply (hA a) hU, withDensity_apply _ (hA a hU), ← lintegral_indicator (hA a hU)]
    rfl
  simp_rw [hTerm]
  exact (lintegral_finsetSum _ (fun a _ ↦ hF a)).symm

def orientedRadialRankLabel (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    OrientedLineLabels W L ≃ OrientedLineLabels W L := by
  let f (i : OrientedLineLabels W L) := (i.1, periodicRadialRankLineIndex i.1 s z i.2 A)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b, i⟩ ⟨c, j⟩ h
    have hbc : b = c := congrArg Prod.fst h
    subst c
    exact Prod.ext rfl ((bijective_periodicRadialRankLineIndex b s z A).1 (congrArg Prod.snd h))
  · rintro ⟨b, j⟩
    obtain ⟨i, hi⟩ := (bijective_periodicRadialRankLineIndex b s z A).2 j
    exact ⟨(b, i), Prod.ext rfl hi⟩

theorem orientedRadialRankLabel_apply (s : ℝ) (z : ℂ) (A : BandMatrix W L) (i : OrientedLineLabels W L) :
    orientedRadialRankLabel s z A i = (i.1, periodicRadialRankLineIndex i.1 s z i.2 A) := rfl

def readRankedAnchorAssignment (s : ℝ) (z : ℂ) (p : FullAnchorInput W L) : FullAnchorInput W L :=
  (p.1, fun i ↦ p.2 (orientedRadialRankLabel s z p.1 i))

theorem measurable_readRankedAnchorAssignment (s : ℝ) (z : ℂ) :
    Measurable (readRankedAnchorAssignment (W := W) (L := L) s z) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro i
  have hJ : Measurable (fun p : FullAnchorInput W L ↦ periodicRadialRankLineIndex i.1 s z i.2 p.1) :=
    (measurable_periodicRadialRankLineIndex i.1 s z i.2).comp measurable_fst
  have hF (j : Index) : Measurable (fun p : FullAnchorInput W L ↦ p.2 (i.1, j)) :=
    (measurable_pi_apply (i.1, j)).comp measurable_snd
  exact measurable_selectedReadout hJ hF

def rankedAnchorAssignmentLaw (W L : ℕ) [NeZero L] (s : ℝ) (z : ℂ) : Measure (FullAnchorInput W L) :=
  familyLineAnchorLaw (fun i : OrientedLineLabels W L ↦ i.1)
    (fun i A ↦ periodicRadialRankLineIndex i.1 s z i.2 A)

theorem map_fullOrientedLineAnchorLaw_readRankedAnchorAssignment (s : ℝ) (z : ℂ) :
    (fullOrientedLineAnchorLaw W L).map (readRankedAnchorAssignment s z) = rankedAnchorAssignmentLaw W L s z := by
  let J := OrientedLineLabels W L
  letI : DecidableEq J := fun a b ↦ Classical.propDecidable (a = b)
  let left (i : J) := i.1
  let labels (i : J) (_ : BandMatrix W L) := i.2
  let rank (i : J) := periodicRadialRankLineIndex i.1 s z i.2
  have hRank (i : J) : Measurable (rank i) := measurable_periodicRadialRankLineIndex i.1 s z i.2
  ext U hU
  rw [Measure.map_apply (measurable_readRankedAnchorAssignment s z) hU]
  change familyLineAnchorLaw left labels (readRankedAnchorAssignment s z ⁻¹' U) =
    familyLineAnchorLaw left rank U
  rw [familyLineAnchorLaw_apply_integral left (fun _ ↦ measurable_const)
    (measurable_readRankedAnchorAssignment s z hU), familyLineAnchorLaw_apply_integral left hRank hU]
  apply lintegral_congr
  intro A
  let e := orientedRadialRankLabel s z A
  let E : (J → Fin L) ≃ (J → Fin L) := Equiv.piCongrLeft' (fun _ : J ↦ Fin L) e.symm
  let g (a : J → Fin L) := if (A, a) ∈ U then familyLineAnchorWeight left rank A a else 0
  have hWeight (a : J → Fin L) :
      familyLineAnchorWeight left labels A a = familyLineAnchorWeight left rank A (E a) := by
    unfold familyLineAnchorWeight
    exact (e.prod_comp (fun i ↦ orientedLineMaximizerWeight (left i) A (labels i A) (a i))).symm
  change (∑ a : J → Fin L, if (A, E a) ∈ U then familyLineAnchorWeight left labels A a else 0) =
    ∑ a : J → Fin L, g a
  calc
    _ = ∑ a : J → Fin L, g (E a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hWeight]
    _ = _ := E.sum_comp g

theorem map_fullOrientedLineAnchorLaw_centerAtRankReference (s : ℝ) (z : ℂ)
    (r : OrientedLineLabels W L) :
    (fullOrientedLineAnchorLaw W L).map (centerAtFamilyReference r ∘ readRankedAnchorAssignment s z) =
      (familyCenteredRelativeLaw r (fun i ↦ i.1) (fun i ↦ periodicRadialRankLineIndex i.1 s z i.2)).prod
        (uniformOn (univ : Set (Fin L))) := by
  rw [← Measure.map_map (measurable_centerAtFamilyReference r) (measurable_readRankedAnchorAssignment s z),
    map_fullOrientedLineAnchorLaw_readRankedAnchorAssignment]
  exact map_familyLineAnchorLaw_centerAtFamilyReference r (fun i ↦ i.1)
    (fun i ↦ measurable_periodicRadialRankLineIndex i.1 s z i.2)
    (fun i ↦ periodicRadialRankLineIndex_rotateRingBlocks i.1 s z i.2)

end NHBandPoisson
