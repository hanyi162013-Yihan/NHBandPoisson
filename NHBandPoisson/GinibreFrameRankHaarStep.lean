module

public import NHBandPoisson.GinibreFrameRowHaarCancellation
public import NHBandPoisson.GinibreFrameTriangularHaar

/-! Adding one exact closing row leaves only the averaged-weight Jacobian. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "J" => Fin (n+1)
local notation "I" => Fin k
local notation "X" => HermitianMatrixCoordinates k
local notation "V" => (Fin n → I → ℂ)
local notation "M" => Matrix I I ℂ

theorem exp_sum_ginibreFrameHaarLogDensity_rank_step
    (a : Fin n → ℝ) (x : Fin n → X) (z : V) (B : M) (hB : B.IsLowerTriangular)
    (hDiag : ∀ j, B j j=Complex.ofReal (Real.exp ((∑ i, a i/2)-(∑ i, (x i).1 j/2)))) :
    Real.exp (∑ i, ginibreFrameHaarLogDensity
        ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))) =
      Real.exp (∑ i, ginibreFrameHaarLogDensity (x i))*(Complex.normSq B.det)⁻¹ := by
  let b (j : I) := (∑ i, a i/2)-(∑ i, (x i).1 j/2)
  let s := ∑ j, b j
  have hD : B.det=(Real.exp s:ℂ) := by
    rw [Matrix.det_of_isLowerTriangular B hB]
    simp only [hDiag,← Complex.ofReal_prod,← Real.exp_sum,b,s]
  have hC : (Complex.normSq B.det)⁻¹=Real.exp (-(2*s)) := by
    rw [hD,Complex.normSq_ofReal,← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  rw [hC,← Real.exp_add]
  congr 1
  simp only [ginibreFrameHaarLogDensity_splitLast]
  have hSum : ∑ j, ((∑ i, a i/2)-(∑ i, (x i).1 j/2)) =
      (k:ℝ)*((∑ i, a i)/2) - ((∑ i, ∑ j, (x i).1 j)/2) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm (f:=fun j i ↦ (x i).1 j)]
  unfold s b
  rw [hSum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem lintegral_ginibreFrameRankHaarStep
    (a : Fin n → ℝ) (x : Fin n → X) (E : J → M) (hE : IsUnit (∑ i, E i).det)
    (hB : (E (Fin.last n)).IsLowerTriangular)
    (hDiag : ∀ j, E (Fin.last n) j j=
      Complex.ofReal (Real.exp ((∑ i, a i/2)-(∑ i, (x i).1 j/2))))
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : V, ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity
        ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))))*f z) =
      ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i))) *
        (ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight E).det)⁻¹) *
          ∫⁻ z, f (ginibreFrameFreeRowShift E z)) := by
  have hLast : IsUnit (E (Fin.last n)).det := by
    rw [Matrix.det_of_isLowerTriangular _ hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [hDiag]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  simp_rw [exp_sum_ginibreFrameHaarLogDensity_rank_step a x _ _ hB hDiag,
    ENNReal.ofReal_mul (Real.exp_nonneg _),mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ginibreFrameFreeRowShift_cancel E hE hLast hf]

end NHBandPoisson
