module

public import NHBandPoisson.GaussianAffineRootCount
public import NHBandPoisson.ResolventPencilLogBound

/-! Roots at zeros of the selected coefficient are deterministic almost
surely, unless all affine coefficients vanish identically. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem ae_gaussianAffine_root_iff_common_at_coefficientZeros
    {σ : ℝ≥0} (hσ : 0<σ) (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (i : J) (hFinite : {w | a w i=0}.Finite) (c : ℂ) (hc : c≠0) :
    ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
      ∀ w, a w i=0 →
        (gaussianRowAction (a w) x+c*m w=0 ↔ (∀ j, a w j=0) ∧ m w=0) := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  have hEach (w : ℂ) : ∀ᵐ x ∂μ,
      (gaussianRowAction (a w) x+c*m w=0 ↔ (∀ j, a w j=0) ∧ m w=0) := by
    by_cases h : ∃ j, a w j≠0
    · filter_upwards [ae_gaussianRowAction_ne_of_coefficient hσ (a w) h (-(c*m w))] with x hx
      constructor
      · intro he
        exact (hx (eq_neg_of_add_eq_zero_left he)).elim
      · intro he
        obtain ⟨j,hj⟩ := h
        exact (hj (he.1 j)).elim
    · push Not at h
      filter_upwards with x
      simp [gaussianRowAction,h,hc]
  exact hFinite.eventually_all.mpr (fun w _ ↦ hEach w)

/-- Common roots depend only on the regression coefficients and mean. -/
def commonAffineRoots (a : ℂ → J → ℂ) (m : ℂ → ℂ) (z u : ℂ) (r : ℝ) : Set ℂ :=
  {w | w∈ball u r ∧ w≠z ∧ (∀ j, a w j=0) ∧ m w=0}

def affineRootsAwayFromPin (a : ℂ → J → ℂ) (m : ℂ → ℂ) (c z u : ℂ) (r : ℝ)
    (x : J → ℂ) : Set ℂ :=
  {w | w∈ball u r ∧ w≠z ∧ gaussianRowAction (a w) x+c*m w=0}

variable [DecidableEq J]

/-- The common roots are disjoint from the simple roots in the Gaussian
coordinate chart. Both sets contribute to the total count. -/
theorem gaussianAffineRegularRootCount_add_common_le (a : ℂ → J → ℂ) (m : ℂ → ℂ)
    (c z u : ℂ) (r : ℝ) (i : J) (x : J → ℂ) (hPin : a z i=0) :
    gaussianAffineRegularRootCount a m c u r i x + ((commonAffineRoots a m z u r).encard:ℝ≥0∞) ≤
      ((affineRootsAwayFromPin a m c z u r x).encard:ℝ≥0∞) := by
  let S : Set ℂ := {w | w∈ball u r ∧ a w i≠0 ∧ gaussianRowAction (a w) x+c*m w=0 ∧
    gaussianRowAction (fun j ↦ deriv (fun w' ↦ a w' j) w) x+c*deriv m w≠0}
  let T := commonAffineRoots a m z u r
  have hDisjoint : Disjoint S T := Set.disjoint_left.mpr fun w hw ht ↦ hw.2.1 (ht.2.2.1 i)
  have hSubset : S∪T⊆affineRootsAwayFromPin a m c z u r x := by
    intro w hw
    rcases hw with hw | hw
    · refine ⟨hw.1,fun he ↦ hw.2.1 (he.symm ▸ hPin),hw.2.2.1⟩
    · refine ⟨hw.1,hw.2.1,?_⟩
      simp [gaussianRowAction,hw.2.2.1,hw.2.2.2]
  change (S.encard:ℝ≥0∞)+(T.encard:ℝ≥0∞)≤_
  rw [← ENat.toENNReal_add,← Set.encard_union_eq hDisjoint]
  exact ENat.toENNReal_mono (Set.encard_le_encard hSubset)

/-- If roots away from the pin are simple and roots outside the selected
chart are common, the two contributions exhaust the physical count. -/
theorem affineRootsAwayFromPin_count_eq_regular_add_common
    (a : ℂ → J → ℂ) (m : ℂ → ℂ) (c z u : ℂ) (r : ℝ) (i : J) (x : J → ℂ)
    (hPin : a z i=0)
    (hCommon : ∀ w, a w i=0 →
      (gaussianRowAction (a w) x+c*m w=0 ↔ (∀ j, a w j=0) ∧ m w=0))
    (hSimple : ∀ w∈affineRootsAwayFromPin a m c z u r x,
      gaussianRowAction (fun j ↦ deriv (fun v ↦ a v j) w) x+c*deriv m w≠0) :
    ((affineRootsAwayFromPin a m c z u r x).encard:ℝ≥0∞) =
      gaussianAffineRegularRootCount a m c u r i x + ((commonAffineRoots a m z u r).encard:ℝ≥0∞) := by
  apply le_antisymm _ (gaussianAffineRegularRootCount_add_common_le a m c z u r i x hPin)
  let S : Set ℂ := {w | w∈ball u r ∧ a w i≠0 ∧ gaussianRowAction (a w) x+c*m w=0 ∧
    gaussianRowAction (fun j ↦ deriv (fun w' ↦ a w' j) w) x+c*deriv m w≠0}
  let T := commonAffineRoots a m z u r
  have hDisjoint : Disjoint S T := Set.disjoint_left.mpr fun w hw ht ↦ hw.2.1 (ht.2.2.1 i)
  have hSubset : affineRootsAwayFromPin a m c z u r x⊆S∪T := by
    intro w hw
    by_cases h : a w i=0
    · exact Or.inr ⟨hw.1,hw.2.1,(hCommon w h).mp hw.2.2⟩
    · exact Or.inl ⟨hw.1,h,hw.2.2,hSimple w hw⟩
  change _≤(S.encard:ℝ≥0∞)+(T.encard:ℝ≥0∞)
  rw [← ENat.toENNReal_add,← Set.encard_union_eq hDisjoint]
  exact ENat.toENNReal_mono (Set.encard_le_encard hSubset)

end NHBandPoisson
