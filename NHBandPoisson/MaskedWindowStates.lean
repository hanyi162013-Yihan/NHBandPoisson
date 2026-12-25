module

public import NHBandPoisson.PhysicalLeafMatching
public import NHBandPoisson.FiniteFamilyMatchingContinuousTest

/-! Masking finite samples with a point outside the observation window
preserves measurability and supports restriction of a matching. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson

def maskedPositions {J : Type*} (x : J→ℂ) (a : ℂ) (keep : J→Prop) (j : J) : ℂ := by
  classical
  exact if keep j then x j else a

theorem mem_window_of_maskedPositions_iff {J : Type*} {B : Set ℂ} {a : ℂ} (ha : a∉B)
    (x : J→ℂ) (keep : J→Prop) (j : J) :
    maskedPositions x a keep j∈B ↔ x j∈B ∧ keep j := by
  classical
  by_cases h : keep j <;> simp [maskedPositions,h,ha]

def maskedWindowIndexEquiv {J : Type*} [Fintype J] {B : Set ℂ} {a : ℂ} (ha : a∉B)
    (x : J→ℂ) (keep : J→Prop) :
    ↥(selectedIndices B (maskedPositions x a keep))≃{j : ↥(selectedIndices B x) // keep j.val} where
  toFun j :=
    let h := (mem_window_of_maskedPositions_iff ha x keep j.val).mp
      ((mem_selectedIndices_iff B _ _).mp j.property)
    ⟨⟨j.val,(mem_selectedIndices_iff B _ _).mpr h.1⟩,h.2⟩
  invFun j := ⟨j.val.val,(mem_selectedIndices_iff B _ _).mpr
    ((mem_window_of_maskedPositions_iff ha x keep _).mpr
      ⟨(mem_selectedIndices_iff B _ _).mp j.val.property,j.property⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem maskedWindowIndexEquiv_apply_location {J : Type*} [Fintype J] {B : Set ℂ} {a : ℂ}
    (ha : a∉B) (x : J→ℂ) (keep : J→Prop) (j : ↥(selectedIndices B (maskedPositions x a keep))) :
    maskedPositions x a keep j.val=x ((maskedWindowIndexEquiv ha x keep j).val.val) := by
  classical
  have h := (maskedWindowIndexEquiv ha x keep j).property
  change keep j.val at h
  simp only [maskedPositions,ite_eq_left h]
  rfl

theorem matchesWithin_windowStates_of_indexEquiv {J K : Type*} [Fintype J] [Fintype K]
    (B : Set ℂ) (x : J→ℂ) (y : K→ℂ) {r : ℝ}
    (e : ↥(selectedIndices B x)≃↥(selectedIndices B y))
    (h : ∀ i,dist (x i.val) (y (e i).val)≤r) :
    MatchesWithin r (windowState B x) (windowState B y) := by
  let f := selectedWindowActiveEquiv B x
  let g := selectedWindowActiveEquiv B y
  refine ⟨f.symm.trans (e.trans g),?_⟩
  intro j
  have h₁ := windowState_selectedWindowActiveEquiv B x (f.symm j)
  have h₁' : (windowState B x).2 j.val=x (f.symm j).val := by
    change (windowState B x).2 (f (f.symm j)).val=x (f.symm j).val at h₁
    simpa only [Equiv.apply_symm_apply] using h₁
  rw [h₁']
  change ‖x (f.symm j).val-(windowState B y).2 (selectedWindowActiveEquiv B y (e (f.symm j))).val‖≤r
  rw [windowState_selectedWindowActiveEquiv,← dist_eq_norm]
  exact h (f.symm j)

theorem matchesWithin_maskedWindowStates_of_matching {J K : Type*} [Fintype J] [Fintype K]
    {B : Set ℂ} {a : ℂ} (ha : a∉B) (x : J→ℂ) (y : K→ℂ) (keep : J→Prop) (retain : K→Prop)
    {r : ℝ} (e : ↥(selectedIndices B x)≃↥(selectedIndices B y))
    (h : ∀ j,dist (x j.val) (y (e j).val)≤r)
    (hMark : ∀ j : ↥(selectedIndices B x),keep j.val ↔ retain (e j).val) :
    MatchesWithin r (windowState B (maskedPositions x a keep))
      (windowState B (maskedPositions y a retain)) := by
  let f := maskedWindowIndexEquiv ha x keep
  let g := maskedWindowIndexEquiv ha y retain
  let e' : {j : ↥(selectedIndices B x) // keep j.val}≃{j : ↥(selectedIndices B y) // retain j.val} :=
    { toFun := fun j ↦ ⟨e j.val,(hMark j.val).mp j.property⟩
      invFun := fun j ↦ ⟨e.symm j.val,(hMark (e.symm j.val)).mpr
        (by rw [Equiv.apply_symm_apply]; exact j.property)⟩
      left_inv := fun j ↦ Subtype.ext (Equiv.symm_apply_apply e j.val)
      right_inv := fun j ↦ Subtype.ext (Equiv.apply_symm_apply e j.val) }
  apply matchesWithin_windowStates_of_indexEquiv B _ _ (f.trans (e'.trans g.symm))
  intro j
  rw [maskedWindowIndexEquiv_apply_location ha x keep,maskedWindowIndexEquiv_apply_location ha y retain]
  change dist (x (f j).val.val) (y (g (g.symm (e' (f j)))).val.val)≤r
  rw [Equiv.apply_symm_apply]
  exact h (f j).val

open scoped Classical in
theorem measure_configuration_maskedWindowState {J : Type*} [Fintype J]
    {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D) {a : ℂ} (ha : a∉B)
    (x : J→ℂ) (keep : J→Prop) :
    (configuration (windowState B (maskedPositions x a keep))).measure D=
      ∑ j : J,if x j∈D∩B ∧ keep j then (1:ℝ≥0∞) else 0 := by
  classical
  rw [measure_configuration_windowState_eq_restrict B hB,Measure.restrict_apply hD]
  change (∑ j,Measure.dirac (maskedPositions x a keep j)) (D∩B)=_
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.dirac_apply' _ (hD.inter hB)]
  by_cases hj : keep j
  · simp [maskedPositions,hj,indicator]
  · have ha' : a∉D∩B := fun h ↦ ha h.2
    simp [maskedPositions,hj,indicator,ha']

end NHBandPoisson
