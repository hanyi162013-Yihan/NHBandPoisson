module

public import PeriodicBands.BoundedComplexPairSeparation

/-! # One bounded separation test has uniformly positive probability for a finite complex-law family -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_family_centered_complex_bounded_pair_separation
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw) :
    ∃ δ M p : ℝ, 0 < δ ∧ 0 < M ∧ 0 < p ∧
      ∀ f, p ≤ ((laws f).law.prod (laws f).law).real
        {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M} := by
  classical
  choose δ M hδ hM hp using fun f => centered_complex_bounded_pair_separation (laws f)
  let δ₀ := Finset.univ.inf' Finset.univ_nonempty δ
  let M₀ := Finset.univ.sup' Finset.univ_nonempty M
  let p := fun f => ((laws f).law.prod (laws f).law).real
    {q : ℂ × ℂ | δ f ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ M f}
  let p₀ := Finset.univ.inf' Finset.univ_nonempty p
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr (fun f _ => hδ f)
  have hM₀ : 0 < M₀ := (hM (Classical.choice inferInstance)).trans_le (Finset.le_sup' M (Finset.mem_univ _))
  have hp₀ : 0 < p₀ := (Finset.lt_inf'_iff _).mpr (fun f _ => hp f)
  refine ⟨δ₀, M₀, p₀, hδ₀, hM₀, hp₀, ?_⟩
  intro f
  apply (Finset.inf'_le p (Finset.mem_univ f)).trans
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro q hq
  exact ⟨(Finset.inf'_le δ (Finset.mem_univ f)).trans hq.1,
    hq.2.trans (Finset.le_sup' M (Finset.mem_univ f))⟩

end PeriodicBands
