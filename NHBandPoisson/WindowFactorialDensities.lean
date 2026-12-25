module

public import NHBandPoisson.FactorialThinningExpansion
public import NHBandPoisson.FiniteWindowConfigurationState
public import Mathlib.Data.List.OfFn

/-! Factorial intensities of bounded-window configurations and the
symmetry and measurability of the tests used for thinning. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace NHBandPoisson

abbrev WindowConfigurationState := FinitePlanarPoisson.State

def windowStatePoints (p : WindowConfigurationState) : List ℂ :=
  List.ofFn (fun i : Fin p.1 ↦ p.2 i.val)

def listConfiguration (l : List ℂ) : PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite l.get

theorem listConfiguration_ofFn {n : ℕ} (x : Fin n → ℂ) :
    listConfiguration (List.ofFn x) = PlanarVagueMeasure.ofFinite x := by
  apply PlanarVagueMeasure.ext_measure
  let e : Fin (List.ofFn x).length ≃ Fin n := finCongr List.length_ofFn
  change (∑ i, Measure.dirac ((List.ofFn x).get i)) = ∑ i, Measure.dirac (x i)
  simp only [List.get_ofFn]
  exact e.sum_comp (fun i ↦ Measure.dirac (x i))

theorem listConfiguration_windowStatePoints (p : WindowConfigurationState) :
    listConfiguration (windowStatePoints p) = FinitePlanarPoisson.configuration p := by
  rw [windowStatePoints,listConfiguration_ofFn]
  apply PlanarVagueMeasure.ext_measure
  let e : Fin p.1 ≃ (Finset.range p.1 : Finset ℕ) :=
    { toFun := fun i ↦ ⟨i.val,Finset.mem_range.mpr i.isLt⟩
      invFun := fun i ↦ ⟨i.val,Finset.mem_range.mp i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change (∑ i : Fin p.1, Measure.dirac (p.2 i.val)) =
    ∑ i : Finset.range p.1, Measure.dirac (p.2 i.val)
  exact e.sum_comp (fun i ↦ Measure.dirac (p.2 i.val))

theorem measure_listConfiguration (l : List ℂ) :
    (listConfiguration l).measure = (l.map Measure.dirac).sum := by
  change (∑ i : Fin l.length, Measure.dirac (l.get i)) = _
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l Measure.dirac)

theorem listConfiguration_perm {l t : List ℂ} (h : l.Perm t) :
    listConfiguration l = listConfiguration t := by
  apply PlanarVagueMeasure.ext_measure
  rw [measure_listConfiguration,measure_listConfiguration]
  exact (h.map Measure.dirac).sum_eq

theorem configurationDifference_perm_left {X : Type*} {s t : List X}
    (h : s.Perm t) (f : List X → ℝ) (hf : ∀ l l', l.Perm l' → f l = f l')
    (u : List X) : configurationDifference f s u = configurationDifference f t u := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih =>
    exact ih (fun l ↦ f (a :: l)-f l)
      (fun l l' h ↦ by rw [hf _ _ (h.cons a),hf _ _ h])
  | swap a b s =>
    change configurationDifference (fun l ↦ (f (b :: a :: l)-f (a :: l))-(f (b :: l)-f l)) s u =
      configurationDifference (fun l ↦ (f (a :: b :: l)-f (b :: l))-(f (a :: l)-f l)) s u
    congr 1
    funext l
    rw [hf _ _ (List.Perm.swap _ _ _)]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ f hf).trans (ih₂ f hf)

theorem measurable_configurationDifference_map {ι : Type*}
    (F : (ι → ℂ) → List ℂ → ℝ)
    (hF : ∀ l : List ι, Measurable (fun x : ι → ℂ ↦ F x (l.map x)))
    (s t : List ι) :
    Measurable (fun x : ι → ℂ ↦ configurationDifference (F x) (s.map x) (t.map x)) := by
  induction s generalizing F with
  | nil => exact hF t
  | cons a s ih =>
    apply ih (fun x l ↦ F x (x a :: l)-F x l)
    intro l
    exact (hF (a :: l)).sub (hF l)

theorem measurable_listConfiguration_map {ι : Type*} (l : List ι) :
    Measurable (fun x : ι → ℂ ↦ listConfiguration (l.map x)) := by
  have h (x : ι → ℂ) : l.map x = List.ofFn (x ∘ l.get) := by
    rw [← List.map_ofFn,List.ofFn_get]
  simp_rw [h,listConfiguration_ofFn]
  exact PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (l.get j))

theorem measurable_configurationDifference_ofFn {j : ℕ} {f : PlanarVagueMeasure → ℝ}
    (hf : Measurable f) :
    Measurable (fun x : Fin j → ℂ ↦ configurationDifference (f ∘ listConfiguration) (List.ofFn x) []) := by
  have h (x : Fin j → ℂ) : List.ofFn x = (List.finRange j).map x := by
    rw [List.finRange, List.map_ofFn]
    rfl
  simp_rw [h]
  exact measurable_configurationDifference_map (fun _ ↦ f ∘ listConfiguration)
    (fun l ↦ hf.comp (measurable_listConfiguration_map l)) (List.finRange j) []

def windowSubconfigurationSum (a : List ℂ → ℝ) (j : ℕ) (p : WindowConfigurationState) : ℝ :=
  (((windowStatePoints p).sublistsLen j).map a).sum

def windowTupleMeasure (σ : Measure ℂ) (j : ℕ) : Measure (Fin j → ℂ) :=
  Measure.pi fun _ ↦ σ

/-- Subconfigurations of size `j` have expected density `rⱼ/j!`
against product window area. The tests are symmetric because each
subset is counted once. This formulation retains the usual ordered
factorial-density normalization. -/
structure HasWindowFactorialDensityAt (μ : Measure WindowConfigurationState) (σ : Measure ℂ)
    (j : ℕ) (r : (Fin j → ℂ) → ℝ) : Prop where
  integrable_density : Integrable r (windowTupleMeasure σ j)
  test : ∀ a : List ℂ → ℝ,
    (∀ l t, l.Perm t → a l = a t) →
    Measurable (fun x : Fin j → ℂ ↦ a (List.ofFn x)) →
    (∃ C : ℝ, ∀ l, l.length = j → |a l| ≤ C) →
    Integrable (windowSubconfigurationSum a j) μ ∧
    (∫ p, windowSubconfigurationSum a j p ∂μ) =
      (∫ x, a (List.ofFn x) * r x ∂windowTupleMeasure σ j) / j.factorial

def HasWindowFactorialDensities (μ : Measure WindowConfigurationState) (σ : Measure ℂ)
    (r : (j : ℕ) → (Fin j → ℂ) → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → HasWindowFactorialDensityAt μ σ j (r j)

theorem HasWindowFactorialDensityAt.integral_choose {μ : Measure WindowConfigurationState}
    {σ : Measure ℂ} {j : ℕ} {r : (Fin j → ℂ) → ℝ}
    (h : HasWindowFactorialDensityAt μ σ j r) :
    Integrable (fun p : WindowConfigurationState ↦ (p.1.choose j : ℝ)) μ ∧
    (∫ p : WindowConfigurationState, (p.1.choose j : ℝ) ∂μ) =
      (∫ x, r x ∂windowTupleMeasure σ j) / j.factorial := by
  have hTest := h.test (fun _ ↦ 1) (fun _ _ _ ↦ rfl) measurable_const
    ⟨1,fun _ _ ↦ abs_one.le⟩
  have hSum (p : WindowConfigurationState) : windowSubconfigurationSum (fun _ ↦ 1) j p = p.1.choose j := by
    simp [windowSubconfigurationSum,windowStatePoints]
  rw [show windowSubconfigurationSum (fun _ ↦ 1) j = _ from funext hSum] at hTest
  simpa only [one_mul] using hTest

theorem HasWindowFactorialDensityAt.integral_thinningCoefficient {μ : Measure WindowConfigurationState}
    {σ : Measure ℂ} {j : ℕ} {r : (Fin j → ℂ) → ℝ}
    (h : HasWindowFactorialDensityAt μ σ j r) (hj : 0 < j)
    {f : PlanarVagueMeasure → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    Integrable (fun p ↦ thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p)) μ ∧
    (∫ p, thinningCoefficient (f ∘ listConfiguration) j (windowStatePoints p) ∂μ) =
      (∫ x, configurationDifference (f ∘ listConfiguration) (List.ofFn x) [] * r x
        ∂windowTupleMeasure σ j) / j.factorial := by
  apply h.test
  · intro l t hp
    exact configurationDifference_perm_left hp _ (fun _ _ h ↦ congrArg f (listConfiguration_perm h)) []
  · exact measurable_configurationDifference_ofFn hf
  · refine ⟨2^(j-1),fun l hl ↦ ?_⟩
    have hNot : l ≠ [] := by rintro rfl; simp at hl; omega
    change |configurationDifference (fun l ↦ f (listConfiguration l)) l []| ≤ _
    simpa only [hl] using
      abs_configurationDifference_le_of_unitInterval (fun l ↦ hf₀ (listConfiguration l)) l [] hNot

end NHBandPoisson
