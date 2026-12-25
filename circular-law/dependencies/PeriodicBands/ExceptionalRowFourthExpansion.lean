module

public import EllipticLaw.Section4.IndependentFourthBound

/-! # The determinant fourth-moment cycle bound permits any one exceptional column in each row; no auxiliary row-sign symmetrization or diagonalization is needed -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
  {e : ι → ι → ℂ → ℂ} {V k : Profile ι} {d : ι → ι}

theorem exceptional_four_permutation_integrable
    (H : ∀ i, RowFourthControls (μ i) (e i) (d i) (V i) (k i)) (p : Fin 4 → Equiv.Perm ι) :
    Integrable (fourPermutationValue e p) (Measure.pi (fun i => Measure.pi (μ i))) := by
  have h := Integrable.fintype_prod_dep (fun i => (H i).rowFourValue_integrable (fun r => p r i))
  apply h.congr
  filter_upwards [] with x
  exact (fourPermutationValue_eq_row_product e p x).symm

theorem exceptional_non_even_four_permutation_zero
    (H : ∀ i, RowFourthControls (μ i) (e i) (d i) (V i) (k i))
    (p : Fin 4 → Equiv.Perm ι) (hp : ¬ EvenPermutationQuadruple p) :
    (∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))) = 0 := by
  rw [fourPermutationValue_integral]
  have he : ∃ i, ¬ EvenQuadrupleRow (fun r => p r i) := by
    by_contra hn
    push Not at hn
    exact hp hn
  obtain ⟨i, hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((H i).non_even_row_integral_zero _ hi)

theorem exceptional_even_four_permutation_bound
    (H : ∀ i, RowFourthControls (μ i) (e i) (d i) (V i) (k i)) (p : EvenPermutationQuadruples ι) :
    ‖∫ x, fourPermutationValue e p.1 x ∂Measure.pi (fun i => Measure.pi (μ i))‖ ≤
      pairFourthWeight V k (quadruplePair p) := by
  rw [fourPermutationValue_integral, norm_prod, pairFourthWeight_row_formula]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  exact (H i).even_row_integral_bound (fun r => p.1 r i) (p.2 i)

theorem exceptional_sum_four_permutation_bound
    (H : ∀ i, RowFourthControls (μ i) (e i) (d i) (V i) (k i)) (hZ : 0 < Matrix.permanent V) :
    (∑ p : Fin 4 → Equiv.Perm ι,
      ‖∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))‖) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V (fun i => (H i).variance_nonneg) hZ k := by
  classical
  let f := fun p : Fin 4 → Equiv.Perm ι =>
    ‖∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))‖
  have he : (∑ p, f p) = ∑ p : EvenPermutationQuadruples ι, f p.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter EvenPermutationQuadruple)
      (p := EvenPermutationQuadruple) (F := evenPermutationQuadruples_fintype ι) (fun p => by simp) f]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · simp only [f, exceptional_non_even_four_permutation_zero H p hp, norm_zero]
  change (∑ p, f p) ≤ _
  rw [he]
  apply (Finset.sum_le_sum (fun p _ => exceptional_even_four_permutation_bound H p)).trans
  exact even_quadruple_weight_sum_bound V k (fun i => (H i).variance_nonneg) hZ (fun i => (H i).fourthRatio_nonneg)

theorem exceptional_independent_phase_fourth_bound
    (w : PermutationPhases ι) (H : ∀ i, RowFourthControls (μ i) (e i) (d i) (V i) (k i))
    (hZ : 0 < Matrix.permanent V) :
    Integrable (fun x => ‖independentPhaseValue w e x‖ ^ 4) (Measure.pi (fun i => Measure.pi (μ i))) ∧
      (∫ x, ‖independentPhaseValue w e x‖ ^ 4 ∂Measure.pi (fun i => Measure.pi (μ i))) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V (fun i => (H i).variance_nonneg) hZ k := by
  have h := finite_sum_fourth_integrable_bound (Measure.pi (fun i => Measure.pi (μ i)))
    w.coeff (entryPermutationProduct e) w.unit_modulus (exceptional_four_permutation_integrable H)
  exact ⟨h.1, h.2.trans (exceptional_sum_four_permutation_bound H hZ)⟩

end PeriodicBands
