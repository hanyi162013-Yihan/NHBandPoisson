module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded

/-! On a compact set, a continuous derivative of order n+1 gives
a uniform remainder for the Taylor polynomial of degree n. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def crossoverLocalTaylor (n : ℕ) (f : E → F) (x v : E) : F :=
  ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℕ) : ℝ)⁻¹ •
    iteratedFDeriv ℝ j f x (fun _ ↦ v)

theorem exists_crossoverLocalTaylor_error_le (n : ℕ) (f : E → F) (K : Set E)
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ (n + 1 : ℕ) f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : E, (∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ K) →
      ‖f (x + v) - crossoverLocalTaylor n f x v‖ ≤ C * ‖v‖ ^ (n + 1) := by
  have hCont : ContinuousOn (iteratedFDeriv ℝ (n + 1) f) K := fun x hx ↦
    ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast le_rfl)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hCont
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro x v hx
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (f := f) (x := x) (y := v)
    (fun t ht ↦ by exact_mod_cast hf _ (hx t ht))
  unfold crossoverLocalTaylor
  rw [hTaylor, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hInt : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)‖ ≤
      D * ‖v‖ ^ (n + 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := D * ‖v‖ ^ (n + 1))
      (f := fun t ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)) ?_
    · simpa only [sub_zero, abs_one, mul_one] using h
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hPow : (1 - t) ^ n ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (sub_nonneg.mpr ht'.2) (sub_le_self _ ht'.1) n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans ?_
    have hDeriv := (iteratedFDeriv ℝ (n + 1) f (x + t • v)).le_opNorm (fun _ ↦ v)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hDeriv
    exact hDeriv.trans (mul_le_mul_of_nonneg_right
      ((hC _ (hx t ht')).trans (le_max_right _ _)) (by positivity))
  have hFact : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [abs_inv, abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hFact)).trans hInt

theorem exists_crossoverLocalTaylor_error_le_at_zero [ProperSpace E]
    (n : ℕ) (f : E → F) (hf : ContDiffAt ℝ (n + 1 : ℕ) f 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ v : E, ‖v‖ ≤ r →
      ‖f v - crossoverLocalTaylor n f 0 v‖ ≤ C * ‖v‖ ^ (n + 1) := by
  obtain ⟨R, hR, hNear⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Metric.closedBall (0 : E) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF (x : E) (hx : x ∈ K) : ContDiffAt ℝ (n + 1 : ℕ) f x := by
    apply hNear
    have hn : ‖x‖ ≤ r := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    rw [dist_zero_right]
    exact hn.trans_lt (by dsimp [r]; linarith)
  obtain ⟨C, hC, hB⟩ := exists_crossoverLocalTaylor_error_le n f K hK hF
  refine ⟨r, hr, C, hC, fun v hv ↦ ?_⟩
  have hSeg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 + t • v ∈ K := by
    simp only [K, Metric.mem_closedBall, dist_zero_right, zero_add, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  simpa only [zero_add] using hB 0 v hSeg

end NHBandPoisson
