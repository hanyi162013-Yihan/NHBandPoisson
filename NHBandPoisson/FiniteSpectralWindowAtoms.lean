module

public import NHBandPoisson.LocallyFiniteVagueOrderedAtoms

/-! A finite ordered atom readout can be restricted by any Borel spectral
test and depends only on the displayed prefix. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped Classical

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]

def spectralWindowRanks (π : X → ℂ) (B : Set ℂ) (m : ℕ) (p : ℕ → X) : Finset ℕ :=
  (Finset.range m).filter fun j ↦ π (p j) ∈ B

theorem measurable_spectralWindowRanks {π : X → ℂ} (hπ : Measurable π)
    {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (spectralWindowRanks π B m) := by
  apply measurable_finset_iff.mpr
  intro j
  have h : Measurable (fun p : ℕ → X ↦ π (p j) ∈ B) :=
    measurableSet_setOfPred.mp ((hπ.comp (measurable_pi_apply j)) hB)
  simpa only [spectralWindowRanks, Finset.mem_filter] using
    (measurable_const (a := j ∈ Finset.range m)).and h

def finiteOrderedAtomReadout (q : Finset ℕ × (ℕ → X)) : LocallyFiniteBorelObservation X :=
  finite (FiniteBorelObservation.ofAtoms q.1 q.2)

theorem measurable_finiteOrderedAtomReadout [SecondCountableTopology X] :
    Measurable (finiteOrderedAtomReadout (X := X)) := by
  apply measurable_from_prod_countable_right
  intro s
  exact (continuous_finite_ofAtoms s).measurable

def finiteSpectralWindowAtoms (π : X → ℂ) (B : Set ℂ) (m : ℕ) (p : ℕ → X) :
    LocallyFiniteBorelObservation X :=
  finiteOrderedAtomReadout (spectralWindowRanks π B m p, p)

theorem measurable_finiteSpectralWindowAtoms [SecondCountableTopology X] {π : X → ℂ} (hπ : Measurable π)
    {B : Set ℂ} (hB : MeasurableSet B) (m : ℕ) :
    Measurable (finiteSpectralWindowAtoms π B m) :=
  measurable_finiteOrderedAtomReadout.comp ((measurable_spectralWindowRanks hπ hB m).prodMk measurable_id)

theorem finiteSpectralWindowAtoms_of_prefix {π : X → ℂ} {B : Set ℂ}
    {m k : ℕ} (hk : k ≤ m) {p : ℕ → X}
    (hOut : ∀ j, k ≤ j → j < m → π (p j) ∉ B) :
    finiteSpectralWindowAtoms π B m p = finiteSpectralWindowAtoms π B k p := by
  unfold finiteSpectralWindowAtoms finiteOrderedAtomReadout spectralWindowRanks
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hB⟩
    exact ⟨lt_of_not_ge fun h ↦ (hOut j h hj) hB, hB⟩
  · rintro ⟨hj, hB⟩
    exact ⟨hj.trans_le hk, hB⟩

theorem finiteSpectralWindowAtoms_congr_prefix {π : X → ℂ} {B : Set ℂ} {k : ℕ}
    {p q : ℕ → X} (hEq : ∀ j < k, p j = q j) :
    finiteSpectralWindowAtoms π B k p = finiteSpectralWindowAtoms π B k q := by
  let S := (Finset.range k).filter fun j ↦ π (p j) ∈ B
  have hSet : S = (Finset.range k).filter (fun j ↦ π (q j) ∈ B) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    by_cases hj : j < k <;> simp [hj, hEq]
  apply ext_measure
  change (∑ j ∈ S, Measure.dirac (p j)) = ∑ j ∈ (Finset.range k).filter (fun j ↦ π (q j) ∈ B), Measure.dirac (q j)
  rw [← hSet]
  exact Finset.sum_congr rfl fun j hj ↦ congrArg Measure.dirac (hEq j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))

end NHBandPoisson.LocallyFiniteBorelObservation
