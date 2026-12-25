module

public import NHBandPoisson.CrossoverFrameWickTruncation
public import NHBandPoisson.CrossoverChannelWickRetainedSum

/-! The positive cubic coefficients and coordinate readouts fit the
labeled Wick block limit, with maximum lag set by the filter cutoff. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverCubicWickLag {k : ℕ} (b : CrossoverCubicWickTerm k) (d : Fin 3) : ℕ :=
  (![b.2.1, b.2.2.1, b.2.2.2] : Fin 3 → ℕ) d + (crossoverFrameCubicComplexIndex b.1.1 d).1.val

def crossoverCubicWickLabel {k : ℕ} (b : CrossoverCubicWickTerm k) (d : Fin 3) : GinibreHermitianComponent (k+1) :=
  crossoverOrientedComponentRealLabel (crossoverFrameCubicComplexIndex b.1.1 d).2
    ((![b.1.2.1, b.1.2.2.1, b.1.2.2.2] : Fin 3 → Fin 2) d)

theorem crossoverCubicWickLag_le {k m : ℕ} {b : CrossoverCubicWickTerm k}
    (hb : b ∈ crossoverCubicWickTerms k (Finset.range m)) (d : Fin 3) :
    crossoverCubicWickLag b d ≤ m := by
  simp only [crossoverCubicWickTerms, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hb
  have h (r : Fin 3) : (crossoverFrameCubicComplexIndex b.1.1 r).1.val < 2 :=
    (crossoverFrameCubicComplexIndex b.1.1 r).1.isLt
  fin_cases d
  · change b.2.1 + (crossoverFrameCubicComplexIndex b.1.1 0).1.val ≤ m
    have := h 0
    omega
  · change b.2.2.1 + (crossoverFrameCubicComplexIndex b.1.1 1).1.val ≤ m
    have := h 1
    omega
  · change b.2.2.2 + (crossoverFrameCubicComplexIndex b.1.1 2).1.val ≤ m
    have := h 2
    omega

theorem crossoverNormalizedChannelWickSumOn_frame {k L : ℕ} (q : ℝ) (T : Finset ℕ)
    (w : ℕ → ℝ) (S : Finset (Fin L)) (x : Fin L × GinibreHermitianComponent (k+1) → ℝ) :
    crossoverNormalizedChannelWickSumOn (crossoverCubicWickTerms k T) crossoverCubicWickLag
      crossoverCubicWickLabel (crossoverCubicWickCoefficient q w) S x =
    (Real.sqrt L)⁻¹ * crossoverFrameInnovationWickSumOn q T w S x := by
  unfold crossoverNormalizedChannelWickSumOn crossoverFrameInnovationWickSumOn
  congr 1
  simp only [Finset.mul_sum, crossoverChannelWickTriple]
  exact Finset.sum_comm

theorem sum_abs_crossoverCubicWickCoefficient {k : ℕ} (q : ℝ) (T : Finset ℕ) (w : ℕ → ℝ) :
    (∑ b ∈ crossoverCubicWickTerms k T, |crossoverCubicWickCoefficient q w b|) =
      (∑ b : CrossoverCubicWickComponent k, |crossoverCubicWickComponentCoefficient q b|) *
        (∑ j ∈ T, |w j|)^3 := by
  unfold crossoverCubicWickTerms crossoverCubicWickCoefficient
  simp only [Finset.sum_product, abs_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Fintype.sum_prod_type]
  ring

end NHBandPoisson
