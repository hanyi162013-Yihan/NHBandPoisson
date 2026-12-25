module

public import NHBandPoisson.CrossoverSchurPinCenteredFloor

/-! Small singular values can be floored without increasing the usual
Gram trace envelope. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

theorem crossoverSchurPinFlooredProduct_le_exp_trace (A : M) {η : ℝ} (hη : η^2 ≤ Real.exp (-1)) :
    crossoverSchurPinFlooredProduct A η ≤ Real.exp (ginibreComplexFrobeniusSq A-(Fintype.card ι:ℝ)) := by
  let h := Matrix.posSemidef_self_mul_conjTranspose A
  let e := crossoverSchurPinGramEigenvalue A
  have h₀ (i : ι) : 0≤e i := h.eigenvalues_nonneg i
  have hsum : ∑ i, e i = ginibreComplexFrobeniusSq A := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.trace_mul_comm Aᴴ A,h.isHermitian.trace_eq_sum_eigenvalues]
    change _ = (∑ i, ((e i:ℝ):ℂ)).re
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  calc
    _ ≤ ∏ i, Real.exp (e i-1) := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ le_max_of_le_right (sq_nonneg η))
      intro i _
      apply max_le
      · simpa only [sub_add_cancel] using Real.add_one_le_exp (e i-1)
      · exact hη.trans (Real.exp_le_exp.mpr (by linarith [h₀ i]))
    _ = _ := by rw [← Real.exp_sum,Finset.sum_sub_distrib,hsum]; simp

theorem crossoverSchurPinBlockProduct_le_exp_trace (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) {η : ℝ}
    (hCap : η^2≤Real.exp (-1)) :
    crossoverSchurPinBlockProduct C η ≤
      Real.exp (ginibreComplexFrobeniusSq C.toBlocks₁₂+ginibreComplexFrobeniusSq C.toBlocks₂₁-2*(Fintype.card ι:ℝ)) := by
  apply (mul_le_mul (crossoverSchurPinFlooredProduct_le_exp_trace _ hCap) (crossoverSchurPinFlooredProduct_le_exp_trace _ hCap)
    (Finset.prod_nonneg (fun i _ ↦ le_max_of_le_right (sq_nonneg η))) (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end NHBandPoisson
