module

public import NHBandPoisson.PoissonNearestSingleSwitchLimit

/-! Nearest-atom changes counted on dyadic grids increase under
refinement. Their expectations are determined by the two-center law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def dyadicSegmentCenter (a b : ℂ) (n j : ℕ) : ℂ :=
  a + (((j : ℝ)/(2 : ℝ)^n : ℝ) : ℂ)*(b-a)

theorem dyadicSegmentCenter_refine (a b : ℂ) (n j : ℕ) :
    dyadicSegmentCenter a b (n+1) (2*j) = dyadicSegmentCenter a b n j := by
  have h : ((2*j : ℕ) : ℝ)/(2 : ℝ)^(n+1) = (j : ℝ)/(2 : ℝ)^n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm ((2 : ℝ)^n) 2, mul_div_mul_left _ _ (by norm_num)]
  simp only [dyadicSegmentCenter, h]

theorem dist_dyadicSegmentCenter_succ (a b : ℂ) (n j : ℕ) :
    dist (dyadicSegmentCenter a b n j) (dyadicSegmentCenter a b n (j+1)) = dist a b/(2 : ℝ)^n := by
  have h : (j : ℝ)/(2 : ℝ)^n - ((j+1 : ℕ) : ℝ)/(2 : ℝ)^n = -(1/(2 : ℝ)^n) := by
    push_cast
    rw [← sub_div, ← neg_div]
    congr 1
    ring
  rw [dist_eq_norm, dyadicSegmentCenter, dyadicSegmentCenter, add_sub_add_left_eq_sub, ← sub_mul,
    ← Complex.ofReal_sub, h, norm_mul, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2 : ℝ)^n), ← dist_eq_norm, dist_comm b a]
  simp only [div_eq_mul_inv, one_mul, mul_comm]

def nearestSwitchIndicator (a b : ℂ) (p : State) : ℕ :=
  if nearestAtomAt a p ≠ nearestAtomAt b p then 1 else 0

private theorem nearestSwitchIndicator_triangle (a b c : ℂ) (p : State) :
    nearestSwitchIndicator a c p ≤ nearestSwitchIndicator a b p+nearestSwitchIndicator b c p := by
  by_cases h : nearestAtomAt a p = nearestAtomAt c p
  · simp [nearestSwitchIndicator,h]
  · by_cases h' : nearestAtomAt a p = nearestAtomAt b p
    · have h'' : nearestAtomAt b p ≠ nearestAtomAt c p := fun he ↦ h (h'.trans he)
      simp [nearestSwitchIndicator,h',h'']
    · simp [nearestSwitchIndicator,h,h']

theorem measurable_nearestSwitchIndicator (a b : ℂ) : Measurable (nearestSwitchIndicator a b) :=
  Measurable.ite (measurableSet_distinctNearestPairEvent a b) measurable_const measurable_const

def dyadicNearestSwitchCount (a b : ℂ) (n : ℕ) (p : State) : ℕ :=
  ∑ j ∈ Finset.range (2^n),
    nearestSwitchIndicator (dyadicSegmentCenter a b n j) (dyadicSegmentCenter a b n (j+1)) p

theorem measurable_dyadicNearestSwitchCount (a b : ℂ) (n : ℕ) :
    Measurable (dyadicNearestSwitchCount a b n) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ measurable_nearestSwitchIndicator _ _

private theorem sum_range_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), f j) =
      ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    omega

theorem monotone_dyadicNearestSwitchCount (a b : ℂ) (p : State) :
    Monotone (fun n ↦ dyadicNearestSwitchCount a b n p) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold dyadicNearestSwitchCount
  rw [pow_succ, mul_comm (2^n) 2, sum_range_pairs]
  apply Finset.sum_le_sum
  intro j _
  rw [show 2*j+1+1 = 2*(j+1) by omega, dyadicSegmentCenter_refine, dyadicSegmentCenter_refine]
  exact nearestSwitchIndicator_triangle _ _ _ _

theorem lintegral_nearestSwitchIndicator (a b : ℂ) :
    (∫⁻ p, (nearestSwitchIndicator a b p : ℝ≥0∞) ∂law) =
      ENNReal.ofReal (nearestAtomDistanceDisagreement (dist a b)) := by
  let E := distinctNearestPairEvent a b
  have hE : MeasurableSet E := measurableSet_distinctNearestPairEvent a b
  have hEq : (fun p ↦ (nearestSwitchIndicator a b p : ℝ≥0∞)) =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext p
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      change nearestAtomAt a p ≠ nearestAtomAt b p at h
      simp [nearestSwitchIndicator,h]
    · rw [indicator_of_notMem h]
      change ¬ nearestAtomAt a p ≠ nearestAtomAt b p at h
      simp [nearestSwitchIndicator,h]
  rw [hEq, lintegral_indicator hE, lintegral_const, one_mul, Measure.restrict_apply_univ,
    ← ofReal_measureReal (measure_ne_top law E)]
  exact congrArg ENNReal.ofReal (real_distinctNearestPairEvent_eq a b)

theorem lintegral_dyadicNearestSwitchCount (a b : ℂ) (n : ℕ) :
    (∫⁻ p, (dyadicNearestSwitchCount a b n p : ℝ≥0∞) ∂law) =
      (2 : ℝ≥0∞)^n * ENNReal.ofReal (nearestAtomDistanceDisagreement (dist a b/(2 : ℝ)^n)) := by
  simp only [dyadicNearestSwitchCount, Nat.cast_sum]
  rw [lintegral_finsetSum]
  · simp_rw [lintegral_nearestSwitchIndicator, dist_dyadicSegmentCenter_succ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · intro j _
    exact (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp
      (measurable_nearestSwitchIndicator _ _)

end NHBandPoisson.PlanarPoissonSample
