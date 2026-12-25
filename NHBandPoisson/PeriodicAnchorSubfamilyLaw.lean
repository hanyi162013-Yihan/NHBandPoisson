module

public import NHBandPoisson.PeriodicRankFamilyAnchorLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! An injective selection of ranks from the full sampled anchor assignment
has exactly the sampling law of the selected family. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]
variable {I J : Type*} [Fintype I] [Fintype J]

local notation "Index" => Fin (Fintype.card (Site W L))

private def lineAnchorWeightMeasure (left : Bool) (A : BandMatrix W L) (j : Index) :
    Measure (Fin L) :=
  Measure.sum fun b : Fin L ↦ orientedLineMaximizerWeight left A j b • Measure.dirac b

private theorem lineAnchorWeightMeasure_singleton (left : Bool) (A : BandMatrix W L)
    (j : Index) (b : Fin L) :
    lineAnchorWeightMeasure left A j {b} = orientedLineMaximizerWeight left A j b :=
  Measure.sum_smul_dirac_singleton

private instance (left : Bool) (A : BandMatrix W L) (j : Index) :
    IsProbabilityMeasure (lineAnchorWeightMeasure left A j) where
  measure_univ := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simpa only [lineAnchorWeightMeasure_singleton] using
      sum_orientedLineMaximizerWeight (NeZero.pos L) left A j

private theorem familyAnchorProduct_apply {K : Type*} [Fintype K] (left : K → Bool)
    (select : K → BandMatrix W L → Index) (A : BandMatrix W L) (C : Set (K → Fin L)) :
    (Measure.pi fun i ↦ lineAnchorWeightMeasure (left i) A (select i A)) C =
      ∑ a : K → Fin L, if a ∈ C then familyLineAnchorWeight left select A a else 0 := by
  have hC : (↑(Finset.univ.filter (· ∈ C)) : Set (K → Fin L)) = C := by
    ext a
    simp
  calc
    _ = ∑ a ∈ Finset.univ.filter (· ∈ C),
        (Measure.pi fun i ↦ lineAnchorWeightMeasure (left i) A (select i A)) {a} := by
          rw [sum_measure_singleton, hC]
    _ = _ := by
      rw [Finset.sum_filter]
      simp only [Measure.pi_singleton, lineAnchorWeightMeasure_singleton, familyLineAnchorWeight]

def selectAnchorSubfamily (e : I → J)
    (p : BandMatrix W L × (J → Fin L)) : BandMatrix W L × (I → Fin L) :=
  (p.1, p.2 ∘ e)

theorem measurable_selectAnchorSubfamily (e : I → J) :
    Measurable (selectAnchorSubfamily (W := W) (L := L) e) := by
  exact measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (e i)).comp measurable_snd)

theorem map_familyLineAnchorLaw_selectAnchorSubfamily {e : I → J} (he : Injective e)
    (left : J → Bool) {select : J → BandMatrix W L → Index}
    (hSelect : ∀ j, Measurable (select j)) :
    (familyLineAnchorLaw left select).map (selectAnchorSubfamily e) =
      familyLineAnchorLaw (left ∘ e) (select ∘ e) := by
  have hF := measurable_selectAnchorSubfamily (W := W) (L := L) e
  ext U hU
  rw [Measure.map_apply hF hU, familyLineAnchorLaw_apply_integral left hSelect (hF hU),
    familyLineAnchorLaw_apply_integral (left ∘ e) (select := select ∘ e) (fun i ↦ hSelect (e i)) hU]
  apply lintegral_congr
  intro A
  let C := (fun a : I → Fin L ↦ (A, a)) ⁻¹' U
  let F (a : J → Fin L) := a ∘ e
  let P (j : J) := lineAnchorWeightMeasure (left j) A (select j A)
  have hEq : (Measure.pi P).map F = Measure.pi (fun i ↦ P (e i)) := by
    have : ∀ j, IsProbabilityMeasure (P j) := fun _ ↦ inferInstanceAs
      (IsProbabilityMeasure (lineAnchorWeightMeasure _ _ _))
    change (Measure.pi P).map (fun a i ↦ a (e i)) = _
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := P) he)
  change (∑ a : J → Fin L, if a ∈ F ⁻¹' C then familyLineAnchorWeight left select A a else 0) =
    ∑ a : I → Fin L, if a ∈ C then familyLineAnchorWeight (left ∘ e) (select ∘ e) A a else 0
  rw [← familyAnchorProduct_apply, ← familyAnchorProduct_apply]
  have hFM : Measurable F := Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  exact (Measure.map_apply hFM C.to_countable.measurableSet).symm.trans (congrArg (· C) hEq)

def readFullRankAnchorSubfamily (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index)
    (p : FullAnchorInput W L) : BandMatrix W L × (I → Fin L) :=
  selectAnchorSubfamily (fun i ↦ (left i, r i)) (readRankedAnchorAssignment s z p)

theorem readFullRankAnchorSubfamily_apply (left : I → Bool) (s : ℝ) (z : ℂ)
    (r : I → Index) (p : FullAnchorInput W L) (i : I) :
    (readFullRankAnchorSubfamily left s z r p).2 i = (readFullRankAnchor (left i) s z (r i) p).2 := rfl

theorem measurable_readFullRankAnchorSubfamily
    (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index) :
    Measurable (readFullRankAnchorSubfamily left s z r) :=
  (measurable_selectAnchorSubfamily _).comp (measurable_readRankedAnchorAssignment _ _)

theorem map_fullOrientedLineAnchorLaw_readFullRankAnchorSubfamily
    (left : I → Bool) (s : ℝ) (z : ℂ) (r : I → Index)
    (hr : Injective (fun i ↦ (left i, r i))) :
    (fullOrientedLineAnchorLaw W L).map (readFullRankAnchorSubfamily left s z r) =
      familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) s z (r i)) := by
  change (fullOrientedLineAnchorLaw W L).map
    (selectAnchorSubfamily (fun i ↦ (left i, r i)) ∘ readRankedAnchorAssignment s z) = _
  rw [← Measure.map_map (measurable_selectAnchorSubfamily _) (measurable_readRankedAnchorAssignment _ _),
    map_fullOrientedLineAnchorLaw_readRankedAnchorAssignment, rankedAnchorAssignmentLaw]
  exact map_familyLineAnchorLaw_selectAnchorSubfamily hr _ (fun i ↦
    measurable_periodicRadialRankLineIndex i.1 s z i.2)

end NHBandPoisson
