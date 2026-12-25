module

public import PeriodicBands.ComparableBandSquares
public import PeriodicBands.ComplexLocalSquareLogReturn

/-! # Fixed aspect and comparable bands give genuine complex negative logarithmic tail return -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

theorem complex_family_fixed_aspect_log_return
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (W : ℕ → ℕ) (A : ℕ) (hA : 0 < A)
    (hSize : ∀ n, 2 * W n + 1 ≤ P.size n) (hAspect : ∀ n, P.size n ≤ A * W n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n i j, Nat.dist i.val j.val ≤ W n → c / (2 * W n + 1 : ℕ) ≤ P.S n i j)
    (hUpper : ∀ n i j, P.S n i j ≤ C / (2 * W n + 1 : ℕ))
    {s : Set ℂ} (hsMeas : MeasurableSet s) (hs : volume s ≠ ⊤)
    (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    {R : ℝ} (hR : 0 ≤ R) (hContain : s ⊆ Metric.closedBall (0 : ℂ) R) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n : ℕ in atTop,
        (∫⁻ y : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
          extendedEmpiricalNegativeLogTail (P.size n) δ
            (fun j => matrixSingularValues (complexVarianceProfileMatrix (P.S n) 0 y.1 -
              Matrix.scalar (Fin (P.size n)) y.2) (P.size n - j - 1))
          ∂(complexFlatEntryMeasure (fun q => laws (tags n q))).prod (volume.restrict s)) < ENNReal.ofReal ε := by
  let v := fun n => balancedBlockWidth (P.size n) A
  have hDim (n : ℕ) : variableBlockDimension (v n) A = P.size n := balancedBlockDimension_eq _ A hA
  let e := fun n => consecutiveBlockEquivFin (v n) A (P.size n) (hDim n)
  have hBlockAspect : ∀ᶠ n : ℕ in atTop, ∀ k < A, P.size n ≤ (2 * A) * v n k := by
    filter_upwards [P.size_tendsto_atTop.eventually (eventually_ge_atTop A)] with n hn
    intro k _
    exact balancedBlockWidth_aspect hA hn k
  have hDiag : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ hk : k < A, ∀ i j : Fin (v n k),
      profileAmbientWeights (P.S n) (e n (variableBlockInclusion (v n) A k hk i))
        (e n (variableBlockInclusion (v n) A k hk j)) ∈ Set.Icc (Real.sqrt c) (Real.sqrt ((A : ℝ) * C)) := by
    apply Eventually.of_forall
    intro n k hk i j
    exact balanced_band_diagonal_weights_comparable hA (hSize n) (hAspect n)
      (P.S n) (P.nonneg n) (hLower n) (hUpper n) k hk i j
  exact complex_family_local_square_log_return P laws tags v A hDim e (2 * A) (by omega)
    hBlockAspect (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hA) hC))
    hDiag hsMeas hs hz2 hR hContain

end PeriodicBands
