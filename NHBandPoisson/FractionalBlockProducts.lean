module

public import NHBandPoisson.OpenGapBondMoment
public import NHBandPoisson.FractionalSum
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Frobenius fractional moments of sums and products of rectangular blocks. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {I J I' J' G : Type*} [Fintype I] [Fintype J]

theorem squareMassPower_eq_ofReal_norm_rpow (p : ℝ) (A : Matrix I J ℂ) :
    squareMassPower p A = ENNReal.ofReal (‖A‖^(2*p)) := by
  unfold squareMassPower
  rw [← frobenius_norm_sq_eq_matrixSquareMass]
  congr 1
  exact (Real.rpow_natCast_mul (norm_nonneg A) 2 p).symm

theorem squareMassPower_rpow (A : Matrix I J ℂ) (p : ℝ) {r : ℝ} (hr : 0≤r) :
    (squareMassPower p A)^r = squareMassPower (p*r) A := by
  unfold squareMassPower
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (matrixSquareMass_nonneg A) _) hr,
    ← Real.rpow_mul (matrixSquareMass_nonneg A)]

theorem squareMassPower_eq_zero_of_zero (p : ℝ) (hp : 0 < p) :
    squareMassPower p (0 : Matrix I J ℂ) = 0 := by
  rw [squareMassPower_eq_ofReal_norm_rpow, norm_zero, Real.zero_rpow (by positivity : 2*p ≠ 0),
    ENNReal.ofReal_zero]

theorem squareMassPower_add_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (A B : Matrix I J ℂ) :
    squareMassPower p (A+B) ≤ squareMassPower p A + squareMassPower p B := by
  have h : 0 < 2*p := by positivity
  simp only [squareMassPower_eq_ofReal_norm_rpow]
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_add_le A B) h.le).trans
      (real_add_rpow_le_sum (norm_nonneg _) (norm_nonneg _) h (by linarith)))

theorem squareMassPower_finset_sum_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (s : Finset G) (A : G → Matrix I J ℂ) :
    squareMassPower p (∑ i ∈ s, A i) ≤ ∑ i ∈ s, squareMassPower p (A i) := by
  simp only [squareMassPower_eq_ofReal_norm_rpow]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s A) (by positivity)).trans
      (real_finset_sum_rpow_le s (fun i ↦ ‖A i‖) (fun _ _ ↦ norm_nonneg _) (by positivity) (by linarith)))

theorem matrixSquareMass_submatrix_le [Fintype I'] [Fintype J']
    (A : Matrix I J ℂ) (e : I' ↪ I) (f : J' ↪ J) :
    matrixSquareMass (A.submatrix e f) ≤ matrixSquareMass A := by
  classical
  unfold matrixSquareMass
  calc
    _ ≤ ∑ j : J', ∑ i : I, ‖A i (f j)‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ = ∑ i ∈ (Finset.univ : Finset I').map e, ‖A i (f j)‖^2 :=
          (Finset.sum_map Finset.univ e (fun i ↦ ‖A i (f j)‖^2)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ j ∈ (Finset.univ : Finset J').map f, ∑ i : I, ‖A i j‖^2 :=
      (Finset.sum_map Finset.univ f (fun j ↦ ∑ i : I, ‖A i j‖^2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem squareMassPower_submatrix_le [Fintype I'] [Fintype J']
    {p : ℝ} (hp : 0≤p) (A : Matrix I J ℂ) (e : I' ↪ I) (f : J' ↪ J) :
    squareMassPower p (A.submatrix e f) ≤ squareMassPower p A :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (matrixSquareMass_nonneg _) (matrixSquareMass_submatrix_le A e f) hp)

theorem lintegral_prod_root_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k : ℕ} (hk : 0 < k) (F : Fin k → X → ℝ≥0∞) (hF : ∀ i, AEMeasurable (F i) μ) :
    (∫⁻ x, ∏ i, (F i x)^(1/(k : ℝ)) ∂μ) ≤ ∏ i, (∫⁻ x, F i x ∂μ)^(1/(k : ℝ)) := by
  apply ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun i _ ↦ hF i)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one_div,
      div_self (show (k : ℝ) ≠ 0 by positivity)]
  · intro i _
    positivity

end NHBandPoisson
