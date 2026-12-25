module

public import PeriodicBands.FairSmallBallFiniteIndex

/-! # Concentration when only a selected coordinate set has nonzero increments -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sampledMass_supported {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : Finset ι)
    (hs : ∀ i, i ∉ s → a i = 0) (ω : ι → Bool) :
    EllipticLaw.sampledMass a ω =
      EllipticLaw.sampledMass (fun i : s => a i) (fun i : s => ω i) := by
  classical
  simp only [EllipticLaw.sampledMass]
  calc
    _ = ∑ i ∈ s, a i * EllipticLaw.bernoulliBit (ω i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      rw [hs i hi, zero_mul]
    _ = _ := Finset.sum_subtype s (fun _ => Iff.rfl) _

theorem signed_fair_scalar_smallBall_supported {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (s : Finset ι) (hs : ∀ i, i ∉ s → a i = 0) {u β : ℝ}
    (hβ : 0 < β) (ha : ∀ i ∈ s, β ≤ |a i|) :
    (EllipticLaw.subsetSamplingMeasure fairChoiceParameter).real
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} ≤
      Real.sqrt 2 / Real.sqrt (s.card + 1) := by
  have hmp := iid_fair_coordinate_restriction_measurePreserving
    (fun i : s => (i : ι)) Subtype.val_injective
  have hMeas : MeasurableSet {ω : s → Bool |
      |EllipticLaw.sampledMass (fun i : s => a i) ω - u| < β / 2} := (Set.toFinite _).measurableSet
  have he := congrArg ENNReal.toReal (hmp.measure_preimage hMeas.nullMeasurableSet)
  have hSet : (fun ω : ι → Bool => fun i : s => ω i) ⁻¹'
      {ω | |EllipticLaw.sampledMass (fun i : s => a i) ω - u| < β / 2} =
      {ω | |EllipticLaw.sampledMass a ω - u| < β / 2} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, ← sampledMass_supported a s hs ω]
  rw [hSet] at he
  have hBound := signed_fair_scalar_smallBall_finite (fun i : s => a i) (u := u) hβ (fun i => ha i i.property)
  simpa [Measure.real] using he.trans_le hBound

end PeriodicBands
