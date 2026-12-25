module

public import NHBandPoisson.PoissonOrderedArrivalLaw
public import NHBandPoisson.PeriodicLocationRadialMatching

/-! Reading the globally ordered Poisson points inside a disk that
contains them preserves their radial rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

theorem atoms_ball_radialSpectralPoint_eq_rank (x : State)
    (hOrder : StrictMono (fun j ↦ ‖radialSpectralPoint x j‖))
    (hAtoms : atoms x = Measure.sum (fun j : ℕ ↦ Measure.dirac (radialSpectralPoint x j))) (k : ℕ) :
    atoms x (ball (0 : ℂ) ‖radialSpectralPoint x k‖) = k := by
  let B := ball (0 : ℂ) ‖radialSpectralPoint x k‖
  have hB : MeasurableSet B := measurableSet_ball
  have hMem (j : ℕ) : radialSpectralPoint x j ∈ B ↔ j < k := by
    simp only [B, mem_ball, dist_zero_right, hOrder.lt_iff_lt]
  have h (j : ℕ) : Measure.dirac (radialSpectralPoint x j) B = if j < k then 1 else 0 := by
    rw [Measure.dirac_apply' _ hB]
    by_cases hj : j < k
    · simp [hj, (hMem j).mpr hj]
    · have hn : radialSpectralPoint x j ∉ B := fun h ↦ hj ((hMem j).mp h)
      simp [hj, hn]
  change atoms x B = _
  rw [hAtoms, Measure.sum_apply _ hB]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range k)]
  · calc
      _ = ∑ _j ∈ Finset.range k, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun j hj ↦
        ite_eq_left (Finset.mem_range.mp hj)
      _ = _ := by simp
  · intro j hj
    rw [ite_eq_right (fun h ↦ hj (Finset.mem_range.mpr h))]

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

def nearestMarkedPoint (x : State) (r : ℕ) : ℂ × ℝ :=
  (PlanarPoissonSample.radialSpectralPoint (forgetLocations x) r, nearestLocationMarks x r)

theorem measurable_nearestMarkedPoint (r : ℕ) : Measurable (fun x : State ↦ nearestMarkedPoint x r) :=
  ((PlanarPoissonSample.measurable_radialSpectralPoint r).comp measurable_forgetLocations).prodMk
    ((measurable_pi_apply r).comp ((measurable_readSelectedLocations PlanarPoissonSample.measurable_radialLabel).comp
      (measurable_forgetLocations.prodMk measurable_locationArray)))

theorem borelWindowCount_eq_card_spectralWindowLabels (k : ℕ) (x : State)
    {B : Set ℂ} (hB : MeasurableSet B) (hSub : B ⊆ ball (0 : ℂ) k) :
    PlanarPoissonSample.borelWindowCount B (forgetLocations x) =
      Fintype.card (SpectralWindowLabels (annularLocationPoints k x) B) := by
  have hW := markedVagueCount_poissonLocationWindow_eq_card k x hB (Subset.rfl : B ⊆ B) hSub
    false (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
  have hM : markedVagueCount (orientedSpectralWindow false B univ) (configuration x) =
      PlanarPoissonSample.borelWindowCount B (forgetLocations x) := by
    unfold markedVagueCount PlanarPoissonSample.borelWindowCount
    rw [measureReal_def, measure_orientedSpectralWindow x false hB MeasurableSet.univ (fun _ _ ↦ mem_univ _)]
  rw [hM] at hW
  let E : {j : SpectralWindowLabels (annularLocationPoints k x) B //
      spectralWindowPoint j ∈ B ×ˢ (univ : Set ℝ)} ≃ SpectralWindowLabels (annularLocationPoints k x) B :=
    ⟨fun j ↦ j.val, fun j ↦ ⟨j, ⟨j.property, mem_univ _⟩⟩, fun j ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have he := Fintype.card_congr E
  refine hW.trans ?_
  convert he using 1
  exact congrArg (fun F : Fintype _ ↦ @Fintype.card _ F) (Subsingleton.elim _ _)

theorem exists_nearestWindowLabel_eq (x : State) (k r : ℕ)
    (hRank : ∀ j, PlanarPoissonSample.isRadialRankedLabel (forgetLocations x) j
      (PlanarPoissonSample.radialLabel (forgetLocations x) j))
    (hOrder : StrictMono (fun j ↦ ‖(nearestMarkedPoint x j).1‖))
    (hAtoms : PlanarPoissonSample.atoms (forgetLocations x) =
      Measure.sum (fun j : ℕ ↦ Measure.dirac (nearestMarkedPoint x j).1))
    (hR : ‖(nearestMarkedPoint x r).1‖ < k) :
    ∃ j : SpectralWindowLabels (annularLocationPoints k x) (ball (0 : ℂ) k),
      spectralWindowPoint j = nearestMarkedPoint x r ∧ finiteStrictRank spectralWindowRadius j = r := by
  let p := PlanarPoissonSample.radialLabel (forgetLocations x) r
  have hm : p.1 < k := by
    have hLow : (p.1 : ℝ) ≤ ‖(nearestMarkedPoint x r).1‖ := ((x p.1).2 p.2).1.property.1
    exact_mod_cast hLow.trans_lt hR
  let B := ball (0 : ℂ) k
  let C := ball (0 : ℂ) ‖(nearestMarkedPoint x r).1‖
  let j : SpectralWindowLabels (annularLocationPoints k x) B :=
    ⟨⟨⟨p.1, hm⟩, ⟨p.2, (hRank r).1⟩⟩, by
      change (nearestMarkedPoint x r).1 ∈ B
      simpa [B, mem_ball, dist_zero_right] using hR⟩
  refine ⟨j, rfl, ?_⟩
  have hSub : C ⊆ B := ball_subset_ball hR.le
  let w := annularLocationPoints k x
  have hCount : PlanarPoissonSample.borelWindowCount C (forgetLocations x) = r := by
    have hm := PlanarPoissonSample.atoms_ball_radialSpectralPoint_eq_rank (forgetLocations x) hOrder hAtoms r
    change PlanarPoissonSample.atoms (forgetLocations x) C = (r : ℝ≥0∞) at hm
    rw [PlanarPoissonSample.atoms_apply_eq_borelWindowCount measurableSet_ball isBounded_ball] at hm
    exact_mod_cast hm
  have he (i : SpectralWindowLabels w B) : spectralWindowRadius i < spectralWindowRadius j ↔
      (w i.val).1 ∈ C := by
    change ‖(w i.val).1‖ < ‖(nearestMarkedPoint x r).1‖ ↔ (w i.val).1 ∈ C
    simp only [C, mem_ball, dist_zero_right]
  let e : {i : SpectralWindowLabels w B // spectralWindowRadius i < spectralWindowRadius j} ≃
      SpectralWindowLabels w C :=
    ⟨fun h ↦ ⟨h.val.val, (he h.val).mp h.property⟩,
      fun h ↦ ⟨⟨h.val, hSub h.property⟩, (he _).mpr h.property⟩,
      fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩
  calc
    finiteStrictRank spectralWindowRadius j = Fintype.card (SpectralWindowLabels w C) :=
      Fintype.card_congr e
    _ = r := (borelWindowCount_eq_card_spectralWindowLabels k x measurableSet_ball hSub).symm.trans hCount

end NHBandPoisson.MarkedPoissonSample
