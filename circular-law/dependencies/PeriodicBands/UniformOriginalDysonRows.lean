module

public import PeriodicBands.OriginalResolventRowBudgets
public import PeriodicBands.OriginalResolventRows

/-! # Actual finite independent-entry Dyson row equations, without profile symmetry -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform_original_upper_dyson_row
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (hRow : ∀ i, ∑ j, S i j = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) (q : ι ⊕ ι) :
    let G := expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) ξ
    ‖z * G (Sum.inr i) q - ξ * G (Sum.inl i) q -
      (∑ j, (S i j : ℂ) * (G (Sum.inr j) (Sum.inr j) * G (Sum.inl i) q)) -
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q‖ ≤ uniformDysonRowError ε ξ := by
  intro G
  let laws := fun _ : ι × ι => uniformRealEntryLaw
  let μ := originalFlatEntryMeasure laws
  let R := originalProfileResolvent S (Matrix.scalar ι z) ξ
  let C := 12 * (Real.sqrt 3) ^ 3 / ξ.im ^ 3
  let f := fun j => ∫ x, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * R x (Sum.inr j) q ∂μ
  let p := fun j => (S i j : ℂ) * (∫ x, R x (Sum.inr j) (Sum.inr j) * R x (Sum.inl i) q ∂μ)
  let e := fun j => (S i j : ℂ) * (∫ x, R x (Sum.inr j) (Sum.inl i) * R x (Sum.inr j) q ∂μ)
  let m := fun j => (S i j : ℂ) * (G (Sum.inr j) (Sum.inr j) * G (Sum.inl i) q)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hTaylor : ‖∑ j, (f j + (p j + e j))‖ ≤ C * Real.sqrt ε := by
    apply probability_weighted_cubic_error_bound (fun j => S i j) (fun j => hS _ _) (hRow i)
      (fun j => hMax _ _) hC
    intro j
    have hMainInt : Integrable (fun x => R x (Sum.inr j) (Sum.inr j) * R x (Sum.inl i) q) μ :=
      originalProfileResolvent_product_integrable laws S (Matrix.scalar ι z) hξ _ _ _ _
    have hExtraInt : Integrable (fun x => R x (Sum.inr j) (Sum.inl i) * R x (Sum.inr j) q) μ :=
      originalProfileResolvent_product_integrable laws S (Matrix.scalar ι z) hξ _ _ _ _
    have hExp := original_bounded_entry_resolvent_expansion laws S hS (Matrix.scalar ι z) i j
      (Real.sqrt_nonneg 3) uniformRealEntryLaw_bounded hξ (Sum.inr j) q
    change ‖f j + (S i j : ℂ) * (∫ x, R x (Sum.inr j) (Sum.inl i) * R x (Sum.inr j) q + R x (Sum.inr j) (Sum.inr j) * R x (Sum.inl i) q ∂μ)‖ ≤ _ at hExp
    rw [integral_add hExtraInt hMainInt, mul_add] at hExp
    convert! hExp using 1
    · congr 1
      dsimp only [p, e]
      ring
    · dsimp only [C]
      ring
  have hExtra : ‖∑ j, e j‖ ≤ ε / ξ.im ^ 2 := by
    have h := original_resolvent_weighted_cross_error laws S (Matrix.scalar ι z) hξ
      (Sum.inl i) q false (fun j => S i j) (fun j => hS _ _) hε (fun j => hMax _ _)
    simpa only [e, R, Bool.false_eq_true, ite_false, ite_true] using! h
  have hCov : ‖∑ j, (p j - m j)‖ ≤ uniformResolventCovarianceRate ε ξ := by
    have h := uniform_resolvent_weighted_covariance S hS (Matrix.scalar ι z) hε hMax hξ
      (fun j => S i j) (fun j => hS _ _) (hRow i)
      (fun j => Sum.inr j) (fun j => Sum.inr j) (fun _ => Sum.inl i) (fun _ => q)
    simpa only [p, m, R, G, mul_sub] using! h
  have hRaw := expectedOriginalProfileResolvent_upper_row laws S z hξ i q
  change (z * G (Sum.inr i) q - ξ * G (Sum.inl i) q) + ∑ j, f j =
    (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q at hRaw
  have h := independent_row_self_consistency_error _ _ f p e m hRaw hTaylor hExtra hCov
  simpa only [m, C, uniformDysonRowError] using! h

theorem uniform_original_lower_dyson_row
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (hCol : ∀ i, ∑ j, S j i = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) (q : ι ⊕ ι) :
    let G := expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S (Matrix.scalar ι z) ξ
    ‖conj z * G (Sum.inl i) q - ξ * G (Sum.inr i) q -
      (∑ j, (S j i : ℂ) * (G (Sum.inl j) (Sum.inl j) * G (Sum.inr i) q)) -
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q‖ ≤ uniformDysonRowError ε ξ := by
  intro G
  let laws := fun _ : ι × ι => uniformRealEntryLaw
  let μ := originalFlatEntryMeasure laws
  let R := originalProfileResolvent S (Matrix.scalar ι z) ξ
  let C := 12 * (Real.sqrt 3) ^ 3 / ξ.im ^ 3
  let f := fun j => ∫ x, ((Real.sqrt (S j i) * x (j, i) : ℝ) : ℂ) * R x (Sum.inl j) q ∂μ
  let p := fun j => (S j i : ℂ) * (∫ x, R x (Sum.inl j) (Sum.inl j) * R x (Sum.inr i) q ∂μ)
  let e := fun j => (S j i : ℂ) * (∫ x, R x (Sum.inl j) (Sum.inr i) * R x (Sum.inl j) q ∂μ)
  let m := fun j => (S j i : ℂ) * (G (Sum.inl j) (Sum.inl j) * G (Sum.inr i) q)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hTaylor : ‖∑ j, (f j + (p j + e j))‖ ≤ C * Real.sqrt ε := by
    apply probability_weighted_cubic_error_bound (fun j => S j i) (fun j => hS _ _) (hCol i)
      (fun j => hMax _ _) hC
    intro j
    have hMainInt : Integrable (fun x => R x (Sum.inl j) (Sum.inl j) * R x (Sum.inr i) q) μ :=
      originalProfileResolvent_product_integrable laws S (Matrix.scalar ι z) hξ _ _ _ _
    have hExtraInt : Integrable (fun x => R x (Sum.inl j) (Sum.inr i) * R x (Sum.inl j) q) μ :=
      originalProfileResolvent_product_integrable laws S (Matrix.scalar ι z) hξ _ _ _ _
    have hExp := original_bounded_entry_resolvent_expansion laws S hS (Matrix.scalar ι z) j i
      (Real.sqrt_nonneg 3) uniformRealEntryLaw_bounded hξ (Sum.inl j) q
    change ‖f j + (S j i : ℂ) * (∫ x, R x (Sum.inl j) (Sum.inl j) * R x (Sum.inr i) q + R x (Sum.inl j) (Sum.inr i) * R x (Sum.inl j) q ∂μ)‖ ≤ _ at hExp
    rw [integral_add hMainInt hExtraInt, mul_add] at hExp
    convert! hExp using 1
    dsimp only [C]
    ring
  have hExtra : ‖∑ j, e j‖ ≤ ε / ξ.im ^ 2 := by
    have h := original_resolvent_weighted_cross_error laws S (Matrix.scalar ι z) hξ
      (Sum.inr i) q true (fun j => S j i) (fun j => hS _ _) hε (fun j => hMax _ _)
    simpa only [e, R, Bool.false_eq_true, ite_false, ite_true] using! h
  have hCov : ‖∑ j, (p j - m j)‖ ≤ uniformResolventCovarianceRate ε ξ := by
    have h := uniform_resolvent_weighted_covariance S hS (Matrix.scalar ι z) hε hMax hξ
      (fun j => S j i) (fun j => hS _ _) (hCol i)
      (fun j => Sum.inl j) (fun j => Sum.inl j) (fun _ => Sum.inr i) (fun _ => q)
    simpa only [p, m, R, G, mul_sub] using! h
  have hRaw := expectedOriginalProfileResolvent_lower_row laws S z hξ i q
  change (conj z * G (Sum.inl i) q - ξ * G (Sum.inr i) q) + ∑ j, f j =
    (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q at hRaw
  have h := independent_row_self_consistency_error _ _ f p e m hRaw hTaylor hExtra hCov
  simpa only [m, C, uniformDysonRowError] using! h

end PeriodicBands
