module

public import PeriodicBands.SelectedComponentVariance

/-! # Uniform boundedness and positive variance for a finite original-law family -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_family_selected_uniform_bounds {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) (boxes : (f : F) → OriginalSelectorBox (laws f)) :
    ∃ B v : ℝ, 0 < B ∧ 0 < v ∧ ∀ f,
      (∀ᵐ x ∂(boxes f).selectedLaw, |x| ≤ B) ∧
      v ≤ ProbabilityTheory.variance (fun x : ℝ => x) (boxes f).selectedLaw := by
  classical
  obtain ⟨fMax, _, hMax⟩ := Finset.univ.exists_max_image (fun f => (boxes f).magnitudeBound) Finset.univ_nonempty
  obtain ⟨fMin, _, hMin⟩ := Finset.univ.exists_min_image
    (fun f => ProbabilityTheory.variance (fun x : ℝ => x) (boxes f).selectedLaw) Finset.univ_nonempty
  refine ⟨(boxes fMax).magnitudeBound,
    ProbabilityTheory.variance (fun x : ℝ => x) (boxes fMin).selectedLaw,
    (boxes fMax).magnitudeBound_pos, (boxes fMin).selectedLaw_variance_pos, ?_⟩
  intro f
  refine ⟨?_, hMin f (Finset.mem_univ f)⟩
  filter_upwards [(boxes f).selectedLaw_bounded] with x hx
  exact hx.trans (hMax f (Finset.mem_univ f))

end PeriodicBands
