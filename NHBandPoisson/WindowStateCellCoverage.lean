module

public import NHBandPoisson.PointStateMatchingCoupling
public import NHBandPoisson.PlanarPoissonWindowState

/-! Almost-sure coverage of the active points by a family of cells. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem windowState_marks_covered_of_count_zero {J I : Type*} [Fintype J]
    (x : J → ℂ) {U : Set ℂ} (hU : MeasurableSet U) {B : I → Set ℂ}
    (hQ : MeasurableSet (⋃ i,B i)) (hAvoid : finitePointWindowCount x (U \ ⋃ i,B i)=0) :
    ∀ j ∈ Finset.range (windowState U x).1, ∃ i,(windowState U x).2 j∈B i := by
  intro j hj
  have hZero : (configuration (windowState U x)).measure (⋃ i,B i)ᶜ = 0 := by
    rw [measure_configuration_windowState_eq_restrict U hU,Measure.restrict_apply hQ.compl,inter_comm]
    change (ofFinite x).measure (U \ ⋃ i,B i) = 0
    rw [measure_ofFinite_eq_windowCount _ (hU.diff hQ),hAvoid,Nat.cast_zero]
  exact Set.mem_iUnion.mp (activeMarks_mem_of_compl_measure_zero (windowState U x) hZero j hj)

theorem ae_windowState_marks_covered_of_count_zero {Ω J I : Type*}
    [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) (X : Ω → J → ℂ)
    {U : Set ℂ} (hU : MeasurableSet U) {B : I → Set ℂ}
    (hQ : MeasurableSet (⋃ i,B i))
    (hAvoid : ∀ᵐ ω ∂μ, finitePointWindowCount (X ω) (U \ ⋃ i,B i) = 0) :
    ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (windowState U (X ω)).1,
      ∃ i,(windowState U (X ω)).2 j∈B i := by
  exact hAvoid.mono fun ω hω ↦ windowState_marks_covered_of_count_zero (X ω) hU hQ hω

theorem PlanarPoissonSample.ae_boundedWindowState_marks_covered {I : Type*}
    (k : ℕ) {U : Set ℂ} (hU : MeasurableSet U) (hUk : U ⊆ ball (0:ℂ) k)
    {B : I → Set ℂ} (hQ : MeasurableSet (⋃ i,B i))
    (hCover : (⋃ i,B i) =ᵐ[(volume : Measure ℂ)] U) :
    ∀ᵐ q ∂PlanarPoissonSample.law, ∀ j ∈ Finset.range (boundedWindowState k U q).1,
      ∃ i,(boundedWindowState k U q).2 j∈B i := by
  have hNull := ae_atoms_null_of_volume_null (hU.diff hQ) (ae_eq_set.mp hCover).2
  filter_upwards [hNull] with q hq j hj
  have hMass : (FinitePlanarPoisson.configuration (boundedWindowState k U q)).measure (⋃ i,B i)ᶜ = 0 := by
    rw [configuration_boundedWindowState k hU hUk]
    change ((atoms q).restrict U) (⋃ i,B i)ᶜ = 0
    rw [Measure.restrict_apply hQ.compl,inter_comm]
    exact hq
  exact Set.mem_iUnion.mp (activeMarks_mem_of_compl_measure_zero (boundedWindowState k U q) hMass j hj)

theorem matchesWithin_of_equal_borelWindowCountVectors (p q : State) {I : Type*}
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hp : ∀ j ∈ Finset.range p.1, ∃ i,p.2 j∈B i)
    (hq : ∀ j ∈ Finset.range q.1, ∃ i,q.2 j∈B i)
    (hEq : borelWindowCountVector B (configuration p) = borelWindowCountVector B (configuration q))
    {r : ℝ} (hDiam : ∀ i x y, x∈B i → y∈B i → ‖x-y‖≤r) :
    MatchesWithin r p q := by
  rw [borelWindowCountVector_configuration hB,borelWindowCountVector_configuration hB] at hEq
  exact matchesWithin_of_equal_cell_counts p q hDis hp hq (congrFun hEq) hDiam

end NHBandPoisson
