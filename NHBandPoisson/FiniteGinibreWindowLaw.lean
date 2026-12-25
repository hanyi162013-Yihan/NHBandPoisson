module

public import NHBandPoisson.BandFactorialDensityTransfer
public import NHBandPoisson.FiniteGinibreEmbeddingMarginal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The determinant gives every factorial density of the finite Ginibre process. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators ComplexConjugate

namespace NHBandPoisson

theorem finiteGinibreDensity_eq_zero_of_lt {N k : ℕ} (h : N < k) (x : Fin k → ℂ) :
    finiteGinibreDensity N x = 0 := by
  let A : Matrix (Fin k) (Fin N) ℂ := .of fun i j ↦ ginibreFeature j.val (x i)
  have hM : A * Aᴴ = Matrix.of (fun i j ↦ finiteGinibreKernel N (x i) (x j)) := by
    ext i j
    simp [A,Matrix.mul_apply,finiteGinibreKernel]
  have hd : (A * Aᴴ).det = 0 := by
    by_contra h₀
    have hRank := (Matrix.rank_mul_le_left A Aᴴ).trans (Matrix.rank_le_card_width A)
    rw [Matrix.rank_of_det_ne_zero h₀,Fintype.card_fin,Fintype.card_fin] at hRank
    exact (not_le_of_gt h) hRank
  unfold finiteGinibreDensity finiteGinibreDet
  rw [← hM,hd,Complex.zero_re]

theorem tupleFactorialIntensity_finiteGinibre (N k : ℕ) :
    tupleFactorialIntensity (finiteGinibreTupleLaw N) id k = finiteGinibreRawMeasure N k := by
  by_cases hk : k ≤ N
  · let c : ℝ≥0∞ := ((N-k).factorial : ℝ≥0∞) / (N.factorial : ℝ≥0∞)
    have h (e : Fin k ↪ Fin N) :
        (finiteGinibreTupleLaw N).map (fun x ↦ id x ∘ e) = c • finiteGinibreRawMeasure N k :=
      map_finiteGinibreTupleLaw_embedding N k e
    have hc : (N.descFactorial k : ℝ≥0∞) * c = 1 := by
      have he := congrArg (fun j : ℕ ↦ (j : ℝ≥0∞)) (Nat.factorial_mul_descFactorial hk)
      push_cast at he
      rw [show c = ((N-k).factorial : ℝ≥0∞) * (N.factorial : ℝ≥0∞)⁻¹ from div_eq_mul_inv _ _,
        ← mul_assoc,mul_comm (N.descFactorial k : ℝ≥0∞),he]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero N)
        (ENNReal.natCast_ne_top _)
    simp only [tupleFactorialIntensity,h,Finset.sum_const,Finset.card_univ,
      Fintype.card_embedding_eq,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      smul_smul,hc,one_smul]
  · have : IsEmpty (Fin k ↪ Fin N) := ⟨fun e ↦ hk (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e)⟩
    simp [tupleFactorialIntensity,finiteGinibreRawMeasure,
      finiteGinibreDensity_eq_zero_of_lt (lt_of_not_ge hk)]

def finiteGinibreWindowStateLaw (N : ℕ) (B : Set ℂ) : Measure WindowConfigurationState :=
  (finiteGinibreTupleLaw N).map (FinitePlanarPoisson.windowState B)

theorem isProbabilityMeasure_finiteGinibreWindowStateLaw (N : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) : IsProbabilityMeasure (finiteGinibreWindowStateLaw N B) :=
  (Measure.isProbabilityMeasure_map_iff
    (FinitePlanarPoisson.measurable_windowState hB).aemeasurable).mpr inferInstance

theorem finiteGinibreWindowStateLaw_hasWindowFactorialDensityAt
    (N k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    HasWindowFactorialDensityAt (finiteGinibreWindowStateLaw N B) (volume.restrict B) k
      (finiteGinibreDensity N) :=
  tupleWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity _ id measurable_id hB _
    (continuous_finiteGinibreDensity N k).measurable (finiteGinibreDensity_nonneg N)
    (tupleFactorialIntensity_finiteGinibre N k)

end NHBandPoisson
