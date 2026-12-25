module

public import NHBandPoisson.GinibreWeightedCovarianceTrace
public import NHBandPoisson.GinibreDeterminantTraceBound
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A subunital positive matrix weighting contracts the flavor
Hilbert–Schmidt energy. The exact site weights are traces of the
positive matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace NHBandPoisson

variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]

omit [DecidableEq κ] in
private theorem re_trace_gram_cross_le (X Y : Matrix κ κ ℂ) :
    (Xᴴ*Y).trace.re ≤ (ginibreComplexFrobeniusSq X+ginibreComplexFrobeniusSq Y)/2 := by
  have h := ginibreComplexFrobeniusSq_nonneg (X-Y)
  have he : (Yᴴ*X).trace.re=(Xᴴ*Y).trace.re := by
    have ht : (Xᴴ*Y)ᴴ=Yᴴ*X := by simp
    rw [← ht,Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]
  simp only [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.trace_sub,Complex.sub_re,he] at h ⊢
  linarith

omit [DecidableEq κ] in
theorem ginibreComplexFrobeniusSq_subunital_flavor_sum (L : J → Matrix ι ι ℂ) (X : J → Matrix κ κ ℂ)
    (hL : ∀ i, (L i).PosSemidef) (hOne : ((1:Matrix ι ι ℂ)-∑ i, L i).PosSemidef) :
    ginibreComplexFrobeniusSq (∑ i, L i ⊗ₖ X i) ≤ ∑ i, (L i).trace.re*ginibreComplexFrobeniusSq (X i) := by
  let m (i j : J) := (L i*L j).trace.re
  let e (i : J) := ginibreComplexFrobeniusSq (X i)
  have hpos (i j : J) := Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _ (hL i) (hL j))
  have hsym (i j : J) : m i j=m j i := congrArg Complex.re (Matrix.trace_mul_comm (L i) (L j))
  have hr (i : J) : (∑ j, m i j) ≤ (L i).trace.re := by
    have hh := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _ (hL i) hOne)).1
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum,Matrix.trace_sub,Matrix.trace_sum,Complex.sub_re,Complex.re_sum] at hh
    exact sub_nonneg.mp hh
  have he (i j : J) : (((L i ⊗ₖ X i)ᴴ)*(L j ⊗ₖ X j)).trace.re =
      m i j*((X i)ᴴ*X j).trace.re := by
    rw [Matrix.conjTranspose_kronecker,(hL i).isHermitian.eq,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Complex.mul_re]
    have hz : (L i*L j).trace.im=0 := by simpa using (hpos i j).2.symm
    rw [hz,zero_mul,sub_zero]
  have hw : (∑ i, ∑ j, m i j*e j) = ∑ i, ∑ j, m i j*e i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]
  calc
    _ = ∑ i, ∑ j, m i j*((X i)ᴴ*X j).trace.re := by
      simp only [ginibreComplexFrobeniusSq_eq_trace_re,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,
        Matrix.trace_sum,Complex.re_sum,he]
      exact Finset.sum_comm
    _ ≤ ∑ i, ∑ j, m i j*((e i+e j)/2) := by
      gcongr with i _ j _
      · exact (hpos i j).1
      · exact re_trace_gram_cross_le (X i) (X j)
    _ = ∑ i, (∑ j, m i j)*e i := by
      simp_rw [show ∀ i j, m i j*((e i+e j)/2)=(m i j*e i+m i j*e j)/2 by intro i j; ring,
        ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_mul]
      rw [hw]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hr i) (ginibreComplexFrobeniusSq_nonneg _)

end NHBandPoisson
