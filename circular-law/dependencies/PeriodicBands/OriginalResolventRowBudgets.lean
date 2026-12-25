module

public import PeriodicBands.UniformResolventCovariance
public import PeriodicBands.OriginalResolventEntryExpansion
public import PeriodicBands.IndependentProfileDysonContraction
public import EllipticLaw.Appendix.PairResolventErrors

/-! # The three vanishing budgets in independent-entry Dyson rows -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem probability_weighted_sqrt_sum_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hSum : ∑ i, w i = 1) {ε : ℝ} (hMax : ∀ i, w i ≤ ε) :
    (∑ i, w i * Real.sqrt (w i)) ≤ Real.sqrt ε := by
  calc
    _ ≤ ∑ i, w i * Real.sqrt ε := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMax i)) (hw i))
    _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]

theorem probability_weighted_cubic_error_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hSum : ∑ i, w i = 1) {ε C : ℝ} (hMax : ∀ i, w i ≤ ε) (hC : 0 ≤ C)
    (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ C * w i * Real.sqrt (w i)) :
    ‖∑ i, f i‖ ≤ C * Real.sqrt ε := by
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, C * w i * Real.sqrt (w i) := Finset.sum_le_sum (fun i _ => hf i)
    _ = C * (∑ i, w i * Real.sqrt (w i)) := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (probability_weighted_sqrt_sum_bound w hw hSum hMax) hC

theorem original_resolvent_weighted_cross_error (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (a b : ι ⊕ ι) (upper : Bool) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ j, w j ≤ ε) :
    ‖∑ j, (w j : ℂ) * (∫ x,
      originalProfileResolvent S D ξ x (if upper then Sum.inl j else Sum.inr j) a *
        originalProfileResolvent S D ξ x (if upper then Sum.inl j else Sum.inr j) b
      ∂originalFlatEntryMeasure laws)‖ ≤ ε / ξ.im ^ 2 := by
  let μ := originalFlatEntryMeasure laws
  let R := originalProfileResolvent S D ξ
  have hi (j : ι) : Integrable (fun x => (w j : ℂ) *
      (R x (if upper then Sum.inl j else Sum.inr j) a * R x (if upper then Sum.inl j else Sum.inr j) b)) μ :=
    (originalProfileResolvent_product_integrable laws S D hξ _ _ _ _).const_mul _
  have he := integral_finsetSum Finset.univ (fun j _ => hi j)
  simp_rw [integral_const_mul] at he
  rw [← he]
  have hBound : ∀ᵐ x ∂μ, ‖∑ j, (w j : ℂ) *
      (R x (if upper then Sum.inl j else Sum.inr j) a * R x (if upper then Sum.inl j else Sum.inr j) b)‖ ≤ ε / ξ.im ^ 2 := by
    apply ae_of_all
    intro x
    have h := weighted_resolvent_half_kernel_norm
      (hermitization (varianceProfileMatrix S D x)) (hermitization_isHermitian _) hξ a b upper upper
      w hε hw hMax (fun _ => 1) (fun _ => by simp) Finset.univ
    simpa only [R, originalProfileResolvent, mul_one] using! h
  simpa only [probReal_univ, mul_one] using! norm_integral_le_of_norm_le_const hBound

theorem uniformResolventCovarianceRate_nonneg {ε : ℝ} (hε : 0 ≤ ε) {ξ : ℂ} (hξ : 0 < ξ.im) :
    0 ≤ uniformResolventCovarianceRate ε ξ := by
  unfold uniformResolventCovarianceRate resolventConcentrationConstant
  positivity

theorem uniform_resolvent_weighted_covariance
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hMax : ∀ i j, S i j ≤ ε) {ξ : ℂ} (hξ : 0 < ξ.im)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1)
    (a b c d : ι → ι ⊕ ι) :
    let R := originalProfileResolvent S D ξ
    let G := expectedOriginalProfileResolvent (fun _ => uniformRealEntryLaw) S D ξ
    ‖∑ j, (w j : ℂ) * ((∫ x, R x (a j) (b j) * R x (c j) (d j)
      ∂originalFlatEntryMeasure (fun _ => uniformRealEntryLaw)) - G (a j) (b j) * G (c j) (d j))‖ ≤
      uniformResolventCovarianceRate ε ξ := by
  intro R G
  apply probability_weighted_complex_norm_bound w hw hSum _ (uniformResolventCovarianceRate_nonneg hε hξ)
  intro j
  exact uniform_original_resolvent_covariance S hS D hε hMax hξ _ _ _ _

theorem independent_row_self_consistency_error (a d : ℂ) (f p e m : ι → ℂ)
    (hRow : a + ∑ j, f j = d) {T U C : ℝ}
    (hTaylor : ‖∑ j, (f j + (p j + e j))‖ ≤ T)
    (hExtra : ‖∑ j, e j‖ ≤ U) (hCov : ‖∑ j, (p j - m j)‖ ≤ C) :
    ‖a - ∑ j, m j - d‖ ≤ T + U + C := by
  have he : a - ∑ j, m j - d = -(∑ j, (f j + (p j + e j))) +
      (∑ j, e j) + (∑ j, (p j - m j)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← hRow]
    ring
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using hTaylor) hExtra)) hCov).trans_eq (by ring))

def uniformDysonRowError (ε : ℝ) (ξ : ℂ) : ℝ :=
  (12 * (Real.sqrt 3) ^ 3 / ξ.im ^ 3) * Real.sqrt ε + ε / ξ.im ^ 2 +
    uniformResolventCovarianceRate ε ξ

theorem uniformDysonRowError_nonneg {ε : ℝ} (hε : 0 ≤ ε) {ξ : ℂ} (hξ : 0 < ξ.im) :
    0 ≤ uniformDysonRowError ε ξ := by
  unfold uniformDysonRowError
  have h := uniformResolventCovarianceRate_nonneg hε hξ
  positivity

theorem uniformDysonRowError_tendsto_zero (ξ : ℂ) :
    Filter.Tendsto (fun ε : ℝ => uniformDysonRowError ε ξ) (nhds 0) (nhds 0) := by
  have h : Continuous (fun ε : ℝ => uniformDysonRowError ε ξ) := by
    unfold uniformDysonRowError uniformResolventCovarianceRate
    fun_prop
  simpa only [uniformDysonRowError, uniformResolventCovarianceRate, Real.sqrt_zero, mul_zero,
    zero_div, zero_add] using h.continuousAt.tendsto (x := (0 : ℝ))

end PeriodicBands
