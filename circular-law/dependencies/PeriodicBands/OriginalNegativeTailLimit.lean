module

public import PeriodicBands.OriginalPotentialAreaError
public import PeriodicBands.NegativeTailRegularizationLimit

/-! # Original circular potential convergence from the genuine negative-tail condition

This interface isolates the remaining least-singular-value input. The profile,
original product laws, fixed-regularization limit and area integrability are
all concrete; only the displayed extended negative-tail condition is an input.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem IndependentProfileSequence.total_variance (P : IndependentProfileSequence) (n : ℕ) :
    (∑ i, ∑ j, P.S n i j) = (P.size n : ℝ) := by
  simp only [P.row_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem original_family_area_mean_convergence_of_negative_tail
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ⊤)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop,
        (∫⁻ p : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ,
          extendedEmpiricalNegativeLogTail (P.size n) δ
            (fun j => matrixSingularValues (varianceProfileMatrix (P.S n) 0 p.1 -
              Matrix.scalar (Fin (P.size n)) p.2) (P.size n - j - 1))
          ∂(originalFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)) < ENNReal.ofReal ε) :
    (∀ n, Integrable (fun p : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ =>
      circularPotentialErrorAt (varianceProfileMatrix (P.S n) 0 p.1) p.2)
      ((originalFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s))) ∧
    Tendsto (fun n => ∫ p : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ,
      circularPotentialErrorAt (varianceProfileMatrix (P.S n) 0 p.1) p.2
      ∂(originalFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)) atTop (nhds 0) := by
  have hTotal (n : ℕ) : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by
    rw [P.total_variance, one_mul]
  have hBound (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hCut : δ ≤ Real.exp (-1)) :=
    original_circularPotentialError_area_bound (P.positive n) P (fun q => laws (tags n q))
      (P.S n) (P.nonneg n) (hTotal n) hsMeas hs hz2 hR hContain hδ hη hη1 hCut
  refine ⟨fun n => (hBound n (Real.exp_pos (-1)) (by norm_num : (0 : ℝ) < 1) le_rfl le_rfl).1, ?_⟩
  let tail := fun δ n => ∫ p : (Fin (P.size n) × Fin (P.size n) → ℝ) × ℂ,
    empiricalNegativeLogTail (P.size n) δ
      (fun j => matrixSingularValues (varianceProfileMatrix (P.S n) 0 p.1 -
        Matrix.scalar (Fin (P.size n)) p.2) (P.size n - j - 1))
      ∂(originalFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)
  have hRealTail : ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop, tail δ n < ε := by
    intro ε hε
    obtain ⟨δ₀, hδ₀, hSmall⟩ := hTail ε hε
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hCut
    filter_upwards [hSmall δ hδ hCut] with n hn
    rw [original_negative_log_tail_integral_bridge (P.positive n) (fun q => laws (tags n q))
      (P.S n) (P.nonneg n) (hTotal n) s hs hz2 δ] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn
  apply tendsto_zero_from_negative_log_tails _ tail
    (fun η n => volume.real s * (∫ x, diskRegularizedError (varianceProfileMatrix (P.S n) 0 x) R η
      ∂originalFlatEntryMeasure (fun q => laws (tags n q))))
    (fun n => integral_nonneg (fun _ => abs_nonneg _)) (Real.exp_pos (-1)) hRealTail
  · intro η hη
    simpa only [mul_zero] using!
      (original_family_uniform_regularized_mean_convergence_C12 P laws tags hR hη).const_mul (volume.real s)
  · intro n δ η hδ hCut hη hη1
    exact (hBound n hδ hη hη1 hCut).2

end PeriodicBands
