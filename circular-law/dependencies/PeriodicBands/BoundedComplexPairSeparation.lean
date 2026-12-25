module

public import PeriodicBands.ComplexPairSeparation

/-! # Positive mass of complex independent pairs with bounded nonzero separation -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 Set
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem centered_complex_bounded_pair_separation (L : CenteredUnitLaw) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      0 < (L.law.prod L.law).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M} := by
  obtain ⟨δ, hδ, hp⟩ := complex_entry_independent_pair_separation L
  let E := {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖}
  let D := fun m : ℕ => {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ (m + 1 : ℝ)}
  have hCover : (⋃ m, D m) = E := by
    ext q
    simp only [mem_iUnion, D, E, mem_setOf_eq]
    constructor
    · rintro ⟨m, hm, _⟩
      exact hm
    · intro hq
      obtain ⟨m, hm⟩ := exists_nat_gt ‖q.1 - q.2‖
      exact ⟨m, hq, by linarith⟩
  have hPos : (L.law.prod L.law) (⋃ m, D m) ≠ 0 := by
    rw [hCover]
    intro he
    have hReal : (L.law.prod L.law).real E = 0 := (measureReal_eq_zero_iff (by finiteness)).mpr he
    linarith
  obtain ⟨m, hm⟩ := exists_measure_pos_of_not_measure_iUnion_null hPos
  refine ⟨δ, m + 1, hδ, by positivity, ?_⟩
  change 0 < (L.law.prod L.law).real (D m)
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

end PeriodicBands
