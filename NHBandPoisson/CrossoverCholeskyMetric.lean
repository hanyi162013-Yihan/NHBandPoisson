module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic

/-! The cone metric in left-translated Cholesky coordinates is the
Hermitian norm of the symmetrized triangular increment. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

theorem trace_crossoverCholeskyMetric_pullback {I : Type*} [Fintype I] [DecidableEq I]
    (H X : Matrix I I ℂ) (hH : IsUnit H.det) :
    let P := H*Hᴴ
    let V := H*(X+Xᴴ)*Hᴴ
    trace ((P⁻¹*V)*(P⁻¹*V))=trace ((X+Xᴴ)*(X+Xᴴ)) := by
  intro P V
  let B := Hᴴ
  let Y := X+Xᴴ
  have hB : IsUnit B.det := by
    unfold B
    rw [Matrix.det_conjTranspose]
    exact hH.map (starRingEnd ℂ)
  have hPV : P⁻¹*V=B⁻¹*Y*B := by
    change (H*B)⁻¹*(H*Y*B)=_
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H⁻¹ H,Matrix.nonsing_inv_mul _ hH,Matrix.one_mul]
  rw [hPV]
  have hBB : B*B⁻¹=1 := Matrix.mul_nonsing_inv _ hB
  have hSimpl : (B⁻¹*Y*B)*(B⁻¹*Y*B)=(B⁻¹*(Y*Y))*B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B B⁻¹,hBB,Matrix.one_mul]
  rw [hSimpl,Matrix.trace_mul_comm,← Matrix.mul_assoc,hBB,Matrix.one_mul]

set_option maxHeartbeats 5900000 in
theorem trace_crossoverCholeskyMetric_coordinates {I : Type*} [Fintype I] [LinearOrder I]
    (X : Matrix I I ℂ) (hLow : ∀ i j, i < j → X i j=0) (hDiag : ∀ i,(X i i).im=0) :
    trace ((X+Xᴴ)*(X+Xᴴ)) =
      ((4*(∑ i,((X i i).re)^2)+2*(∑ i,∑ j,if j < i then Complex.normSq (X i j) else 0):ℝ):ℂ) := by
  let Y := X+Xᴴ
  let A (i j : I) := if i=j then 4*((X i i).re)^2 else 0
  let B (i j : I) := if j < i then Complex.normSq (X i j) else 0
  have hY : Y.IsHermitian := by
    change (X+Xᴴ)ᴴ=X+Xᴴ
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]
  have hGram (i j : I) : Y i j*Y j i=(Complex.normSq (Y i j):ℂ) := by
    have h := congrArg (fun M : Matrix I I ℂ ↦ M j i) hY.eq
    change conj (Y i j)=Y j i at h
    rw [← h,Complex.mul_conj]
  have hEntry (i j : I) : Complex.normSq (Y i j)=A i j+B i j+B j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [Y,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,hLow i j hij,
        zero_add,Complex.normSq_conj,A,B,ite_eq_right hij.ne,ite_eq_right (not_lt_of_ge hij.le),ite_eq_left hij]
    · simp only [Y,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,A,B,
        ite_eq_left rfl,ite_eq_right (lt_irrefl _),add_zero,Complex.normSq_apply,Complex.add_re,
        Complex.add_im,Complex.conj_re,Complex.conj_im,hDiag]
      ring
    · simp only [Y,Matrix.add_apply,Matrix.conjTranspose_apply,Complex.star_def,hLow j i hji,
        map_zero,add_zero,A,B,ite_eq_right hji.ne',ite_eq_right (not_lt_of_ge hji.le),ite_eq_left hji,zero_add]
  have hA : (∑ i,∑ j,A i j)=4*(∑ i,((X i i).re)^2) := by
    simp only [A,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  have hB : (∑ i,∑ j,B j i)=(∑ i,∑ j,B i j) := Finset.sum_comm
  change trace (Y*Y)=_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,hGram,← Complex.ofReal_sum,hEntry,
    Finset.sum_add_distrib,hA,hB,B]
  push_cast
  ring

theorem trace_crossoverCholeskyMetric {I : Type*} [Fintype I] [LinearOrder I]
    (H X : Matrix I I ℂ) (hH : IsUnit H.det)
    (hLow : ∀ i j, i < j → X i j=0) (hDiag : ∀ i,(X i i).im=0) :
    let P := H*Hᴴ
    let V := H*(X+Xᴴ)*Hᴴ
    trace ((P⁻¹*V)*(P⁻¹*V)) =
      ((4*(∑ i,((X i i).re)^2)+2*(∑ i,∑ j,if j < i then Complex.normSq (X i j) else 0):ℝ):ℂ) := by
  exact (trace_crossoverCholeskyMetric_pullback H X hH).trans
    (trace_crossoverCholeskyMetric_coordinates X hLow hDiag)

end NHBandPoisson
