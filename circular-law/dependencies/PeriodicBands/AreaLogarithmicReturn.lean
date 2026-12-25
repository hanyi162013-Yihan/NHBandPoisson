module

public import PeriodicBands.ExpectedLogReturnBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # C.11: expected-area uniform integrability from power quantiles

The finite measure can depend on the dimension and includes both the random
sample and the planar parameter. The final epsilon statement is uniform for
all smaller positive cutoffs. Zero singular values are handled by the
extended-loss bridge, rather than by Real.log's value at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem area_logarithmic_return_of_spectral_bounds
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n) (a d : ℕ)
    (s : (n : ℕ) → Ω n → ℕ → ℝ)
    (hs : ∀ n, ∀ j < M n, Measurable (fun x => s n x j))
    (H : (n : ℕ) → Ω n → ℝ)
    (hH2 : ∀ n, Integrable (fun x => H n x ^ 2) (μ n))
    (E : (n : ℕ) → Set (Ω n)) (hE : ∀ n, MeasurableSet (E n))
    {K Q R V : ℝ} (hK : 1 ≤ K) (hQ0 : 0 ≤ Q) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (p : ℕ → ℝ) (hp : Tendsto p atTop (nhds 0))
    (hMass : ∀ n, (μ n).real Set.univ ≤ V)
    (hProb : ∀ n, (μ n).real (E n) ≤ p n)
    (hf2 : ∀ n, Integrable (fun x => empiricalNegativeLog (M n) (s n x) ^ 2) (μ n))
    (hQ : ∀ n, (∫ x, empiricalNegativeLog (M n) (s n x) ^ 2 ∂μ n) ≤ Q)
    (hMoment : ∀ n, (∫ x, H n x ^ 2 ∂μ n) ≤ R)
    (hH : ∀ n, ∀ x ∉ E n, 1 ≤ H n x)
    (hLeast : ∀ n, ∀ x ∉ E n, ∀ j < M n, 1 / (M n : ℝ) ^ a ≤ s n x j)
    (hQuant : ∀ n, ∀ x ∉ E n, ∀ j < M n, Real.sqrt (M n) ≤ (j : ℝ) →
      (1 / (K * H n x ^ d)) * ((j : ℝ) / M n) ^ d ≤ s n x j) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ᶠ n : ℕ in atTop, (∫ x, empiricalNegativeLogTail (M n) δ (s n x) ∂μ n) < ε := by
  let A : ℝ := 32 * (a : ℝ) ^ 2 + 3 * Real.log K ^ 2 + 96 * (d : ℝ) ^ 2
  let B : ℝ := 3 * (d : ℝ) ^ 2
  let C : ℝ := A * V + B * R
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hA hV) (mul_nonneg hB hR)
  have hSqrt : Tendsto (fun n => Real.sqrt (p n * Q)) atTop (nhds 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using (hp.mul_const Q).sqrt
  intro ε hε
  let T : ℝ := 4 * (C + 1) / ε
  have hT : 0 < T := by dsimp only [T]; positivity
  have hTail : C / T < ε / 2 := by
    apply (div_lt_iff₀ hT).mpr
    have hEq : (ε / 2) * T = 2 * (C + 1) := by dsimp only [T]; field_simp; ring
    rw [hEq]
    linarith
  refine ⟨Real.exp (-T), Real.exp_pos _, ?_⟩
  intro δ hδ hCut
  filter_upwards [hSqrt.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 2))] with n hn
  have hBound := expected_negative_log_return_bound (μ n) (hM n) a d (s n) (hs n)
    (H n) (hH2 n) (hE n) hK hT (hProb n) (hf2 n) (hQ n)
    (hH n) (hLeast n) (hQuant n)
  have hBudget : A * (μ n).real Set.univ + B * (∫ x, H n x ^ 2 ∂μ n) ≤ C :=
    add_le_add (mul_le_mul_of_nonneg_left (hMass n) hA)
      (mul_le_mul_of_nonneg_left (hMoment n) hB)
  have hBound' : (∫ x, empiricalNegativeLogTail (M n) (Real.exp (-T)) (s n x) ∂μ n) < ε := by
    have hDiv := div_le_div_of_nonneg_right hBudget hT.le
    dsimp only [A, B] at hDiv
    linarith
  have hfi := integrable_nonneg_of_integrable_square (μ n)
    (empiricalNegativeLog_measurable (M n) (s n) (hs n)).aestronglyMeasurable
    (fun x => empiricalNegativeLog_nonneg (M n) (s n x)) (hf2 n)
  have hti (t : ℝ) : Integrable (fun x => empiricalNegativeLogTail (M n) t (s n x)) (μ n) :=
    hfi.mono_nonneg (empiricalNegativeLogTail_measurable (M n) t (s n) (hs n)).aestronglyMeasurable
      (ae_of_all (μ n) (fun x => empiricalNegativeLogTail_nonneg (M n) t (s n x)))
      (ae_of_all (μ n) (fun x => empiricalNegativeLogTail_le (M n) t (s n x)))
  exact (integral_mono (hti δ) (hti _) (fun x => empiricalNegativeLogTail_mono_cutoff (M n) (s n x) hCut)).trans_lt hBound'

end PeriodicBands
