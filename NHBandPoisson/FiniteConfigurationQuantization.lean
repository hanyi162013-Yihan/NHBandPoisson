module

public import NHBandPoisson.FiniteWindowConfigurationState

/-! Replacing the points in each cell by its representative moves
every point by at most the cell radius. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson.PlanarVagueMeasure

universe u

/-- Stability of a configuration observable under matching the
locations of a finite list of points. -/
def LocationLipschitz (F : PlanarVagueMeasure→ℝ) (K : ℝ) : Prop :=
  ∀ (J : Type u) [Fintype J],∀ x y : J→ℂ,
    |F (ofFinite x)-F (ofFinite y)|≤K*(∑ j,‖x j-y j‖)

/-- A configuration with the specified multiplicities at the cell
representatives. -/
noncomputable def quantized {I : Type*} [Fintype I] (a : I→ℂ) (n : I→ℕ) : PlanarVagueMeasure :=
  finiteSum (fun i ↦ FinitePlanarPoisson.configuration (n i,fun _ ↦ a i))

theorem measurable_quantized {I : Type*} [Fintype I] (a : I→ℂ) : Measurable (quantized a) :=
  Measurable.of_discrete

private theorem ofFinite_quantized_of_labels {I J : Type*} [Fintype I] [Fintype J]
    (x : J→ℂ) (a : I→ℂ) {B : I→Set ℂ} (g : J→I) (hLabel : ∀ j i,g j=i ↔ x j∈B i) :
    ofFinite (fun j ↦ a (g j))=quantized a (fun i ↦ finitePointWindowCount x (B i)) := by
  classical
  apply ext_measure
  change (∑ j,Measure.dirac (a (g j)))=
    ∑ i,(FinitePlanarPoisson.configuration (finitePointWindowCount x (B i), fun _ ↦ a i)).measure
  simp_rw [FinitePlanarPoisson.measure_configuration,Finset.sum_const,Finset.card_range]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=Finset.univ) (t:=Finset.univ) (g:=g) (fun _ _ ↦ Finset.mem_univ _)
    (fun j ↦ Measure.dirac (a (g j)))]
  apply Finset.sum_congr rfl
  intro i _
  let s := Finset.univ.filter (fun j ↦ g j=i)
  have hCard : s.card=finitePointWindowCount x (B i) := by
    unfold finitePointWindowCount s
    have he : (Finset.univ.filter (fun j ↦ g j=i))=Finset.univ.filter (fun j ↦ x j∈B i) :=
      Finset.filter_congr fun j _ ↦ hLabel j i
    rw [he]
  change (∑ j∈s,Measure.dirac (a (g j)))=_
  calc
    _=∑ _j∈s,Measure.dirac (a i) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _=_ := by rw [Finset.sum_const,hCard]

theorem abs_observable_sub_quantized_le {I : Type*} {J : Type u} [Fintype I] [Fintype J]
    {F : PlanarVagueMeasure→ℝ} {K ε : ℝ} (hF : LocationLipschitz.{u} F K) (hK : 0≤K)
    (x : J→ℂ) (a : I→ℂ) {B : I→Set ℂ}
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hCover : ∀ j,∃ i,x j∈B i) (hNear : ∀ i z,z∈B i → ‖z-a i‖≤ε) :
    |F (ofFinite x)-F (quantized a (fun i ↦ finitePointWindowCount x (B i)))|≤
      K*ε*(Fintype.card J:ℝ) := by
  classical
  choose g hg using hCover
  have hLabel (j : J) (i : I) : g j=i ↔ x j∈B i := by
    constructor
    · intro he
      rw [← he]
      exact hg j
    · intro hi
      by_contra hne
      exact Set.disjoint_left.mp (hDis hne) (hg j) hi
  rw [← ofFinite_quantized_of_labels x a g hLabel]
  refine (hF J x (fun j ↦ a (g j))).trans ?_
  calc
    _≤K*(∑ _j : J,ε) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦ hNear (g j) (x j) (hg j))) hK
    _=_ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem abs_observable_sub_quantized_state_le {I : Type*} [Fintype I]
    {F : PlanarVagueMeasure→ℝ} {K ε : ℝ} (hF : LocationLipschitz.{0} F K) (hK : 0≤K)
    (p : FinitePlanarPoisson.State) (a : I→ℂ) {B : I→Set ℂ}
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hCover : ∀ j∈Finset.range p.1,∃ i,p.2 j∈B i)
    (hNear : ∀ i z,z∈B i → ‖z-a i‖≤ε) :
    |F (FinitePlanarPoisson.configuration p)-
      F (quantized a (fun i ↦ finitePointWindowCount (fun j : Finset.range p.1 ↦ p.2 j.val) (B i)))|≤
      K*ε*(p.1:ℝ) := by
  have h := abs_observable_sub_quantized_le hF hK (fun j : Finset.range p.1 ↦ p.2 j.val) a
    hDis (fun j ↦ hCover j.val j.property) hNear
  simpa only [FinitePlanarPoisson.configuration,Fintype.card_coe,Finset.card_range] using h

end NHBandPoisson.PlanarVagueMeasure

namespace NHBandPoisson.FinitePlanarPoisson

theorem windowState_marks_mem {J : Type*} [Fintype J] (B : Set ℂ) (x : J→ℂ)
    {j : ℕ} (hj : j∈Finset.range (windowState B x).1) : (windowState B x).2 j∈B := by
  classical
  let s := selectedIndices B x
  have h : j<Fintype.card s := Finset.mem_range.mp hj
  change (if h' : j<Fintype.card s then x (((Fintype.equivFin s).symm ⟨j,h'⟩).val) else 0)∈B
  rw [dite_eq_left h]
  exact (Finset.mem_filter.mp ((Fintype.equivFin s).symm ⟨j,h⟩).property).2

end NHBandPoisson.FinitePlanarPoisson
