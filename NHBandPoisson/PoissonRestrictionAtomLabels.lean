module

public import NHBandPoisson.PlanarPoissonWindowState
public import NHBandPoisson.PoissonOrderedSpectralAtoms

/-! Exact equality of a finite configuration with a restricted simple
Poisson configuration identifies its active labels with the atoms. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal Classical

namespace NHBandPoisson.FinitePlanarPoisson

theorem measure_configuration_singleton (p : State) (z : ℂ) :
    (configuration p).measure {z} = ((Finset.range p.1).filter (fun i ↦ p.2 i = z)).card := by
  rw [measure_configuration, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator, Pi.one_apply,
    mem_singleton_iff]
  rw [← Finset.sum_filter]
  simp

theorem exists_activeLabel_of_measure_configuration_singleton_pos (p : State) {z : ℂ}
    (h : 0 < (configuration p).measure {z}) : ∃ i : Fin p.1, p.2 i.val = z := by
  rw [measure_configuration_singleton] at h
  have hCard : 0 < ((Finset.range p.1).filter (fun i ↦ p.2 i = z)).card := by exact_mod_cast h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hCard
  exact ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩, (Finset.mem_filter.mp hj).2⟩

theorem dirac_le_configuration_of_activeLabel (p : State) (i : Fin p.1) :
    Measure.dirac (p.2 i.val) ≤ (configuration p).measure := by
  rw [measure_configuration]
  exact Finset.single_le_sum (f := fun j : ℕ ↦ Measure.dirac (p.2 j))
    (fun _ _ S ↦ by simp only [Measure.coe_zero, Pi.zero_apply]; exact zero_le) (Finset.mem_range.mpr i.isLt)

theorem activeLabels_injective_of_singleton_measure_le_one (p : State)
    (h : ∀ z, (configuration p).measure {z} ≤ 1) : Injective (fun i : Fin p.1 ↦ p.2 i.val) := by
  intro i j he
  let z := p.2 i.val
  let F := (Finset.range p.1).filter (fun k ↦ p.2 k = z)
  have hc := h z
  rw [measure_configuration_singleton] at hc
  have hi : i.val ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, rfl⟩
  have hj : j.val ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, he.symm⟩
  have h1 : F.card ≤ 1 := by exact_mod_cast hc
  exact Fin.ext (Finset.card_le_one.mp h1 _ hi _ hj)

end NHBandPoisson.FinitePlanarPoisson

namespace NHBandPoisson.PlanarPoissonSample

theorem atoms_singleton_apply_of_radialEnumeration (p : State) {z : ℂ}
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j))) :
    atoms p {z} = if z ∈ range (radialSpectralPoint p) then (1 : ℝ≥0∞) else 0 := by
  rw [hA, Measure.sum_apply _ (measurableSet_singleton z)]
  by_cases h : z ∈ range (radialSpectralPoint p)
  · obtain ⟨j, hj⟩ := h
    rw [ite_eq_left ⟨j, hj⟩, tsum_eq_single j]
    · exact Measure.dirac_apply_of_mem (mem_singleton_iff.mpr hj)
    · intro k hk
      rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
      exact indicator_of_notMem (fun hm ↦ hk (hI ((mem_singleton_iff.mp hm).trans hj.symm))) _
  · rw [ite_eq_right h]
    have h0 (j : ℕ) : Measure.dirac (radialSpectralPoint p j) {z} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
      exact indicator_of_notMem (fun hm ↦ h ⟨j, mem_singleton_iff.mp hm⟩) _
    simp only [h0, tsum_zero]

theorem finiteActiveLabels_of_restrictedConfiguration (p : State) (q : FinitePlanarPoisson.State) (D : Set ℂ)
    (hI : Injective (radialSpectralPoint p))
    (hA : atoms p = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint p j)))
    (hR : (FinitePlanarPoisson.configuration q).measure = (atoms p).restrict D) :
    Injective (fun i : Fin q.1 ↦ q.2 i.val) ∧
      range (fun i : Fin q.1 ↦ q.2 i.val) = range (radialSpectralPoint p) ∩ D := by
  have hMass (z : ℂ) :
      (FinitePlanarPoisson.configuration q).measure {z} =
        if z ∈ range (radialSpectralPoint p) ∩ D then (1 : ℝ≥0∞) else 0 := by
    rw [hR, Measure.restrict_apply (measurableSet_singleton z)]
    by_cases hz : z ∈ D
    · have he : ({z} : Set ℂ) ∩ D = {z} := inter_eq_left.mpr (singleton_subset_iff.mpr hz)
      simp only [he, atoms_singleton_apply_of_radialEnumeration p hI hA, mem_inter_iff, hz, and_true]
    · have he : ({z} : Set ℂ) ∩ D = ∅ := (disjoint_singleton_left.mpr hz).inter_eq
      simp [he, hz]
  refine ⟨FinitePlanarPoisson.activeLabels_injective_of_singleton_measure_le_one q (fun z ↦ ?_), ?_⟩
  · rw [hMass]
    split <;> simp
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have h := FinitePlanarPoisson.dirac_le_configuration_of_activeLabel q i {q.2 i.val}
    rw [Measure.dirac_apply_of_mem (mem_singleton _), hMass] at h
    by_contra hn
    rw [ite_eq_right hn] at h
    exact one_ne_zero (le_zero_iff.mp h)
  · intro hz
    have h : 0 < (FinitePlanarPoisson.configuration q).measure {z} := by rw [hMass, ite_eq_left hz]; exact zero_lt_one
    exact FinitePlanarPoisson.exists_activeLabel_of_measure_configuration_singleton_pos q h

end NHBandPoisson.PlanarPoissonSample
