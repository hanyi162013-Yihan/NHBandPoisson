module

public import NHBandPoisson.LeftEigenlineKernel
public import NHBandPoisson.LineLocalization

/-! Theorem 1.2 for the periodic Gaussian block-band ensemble. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

/-- The mass of a typical bulk eigenvector at a prescribed spectral point.
The conditional versions are the normalized Kac--Rice eigenline kernels. -/
def Theorem1_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ), 4 ≤ n + 1 →
    ∀ {δ ε : ℝ}, 0 < δ → δ < 1 → 0 < ε → ε < 1 / 2 →
    ∀ z ∈ bulk δ,
      ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel m n z
        (localizedLineMarks (m + 1) (n + 1) C ε) ∧
      ENNReal.ofReal (1 - ε) ≤ leftPointwiseEigenlineKernel m n z
        (localizedLineMarks (m + 1) (n + 1) C ε)

/-- **Theorem 1.2.** For every prescribed bulk eigenvalue, the conditional
right and left eigenlines have mass at least `1-ε` in a cyclic interval
of at most `C ε⁻⁴ W (W+1)` sites with probability at least `1-ε`. -/
theorem theorem1_2 : Theorem1_2 := by
  refine ⟨800000009, by positivity, ?_⟩
  intro m n hn δ ε hδ _ hε hε₁ z hz
  have hsq : ‖z‖ ^ 2 ≤ 1 - δ := hz
  have hz₁ : ‖z‖ ≤ 1 := by nlinarith only [hsq, hδ, norm_nonneg z]
  refine ⟨rightPointwiseEigenlineKernel_localized m n hn z hz₁ hε hε₁, ?_⟩
  change ENNReal.ofReal (1 - ε) ≤ rightPointwiseEigenlineKernel m n (Complex.conjCLE z) _
  exact rightPointwiseEigenlineKernel_localized m n hn (Complex.conjCLE z) (by simpa using hz₁) hε hε₁

end NHBandPoisson
