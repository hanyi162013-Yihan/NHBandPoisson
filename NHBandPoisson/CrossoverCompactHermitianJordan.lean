module

public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing

/-! The symmetric cubic trace tensor is the coordinate form of the
Hermitian Jordan product under the Frobenius pairing. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverCompactHermitianJordan {k : ℕ} (X Y : M[k]) : M[k] :=
  (1/2:ℂ) • (X*Y+Y*X)

theorem isHermitian_crossoverCompactHermitianJordan {k : ℕ} (X Y : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (crossoverCompactHermitianJordan X Y).IsHermitian := by
  change (crossoverCompactHermitianJordan X Y)ᴴ=crossoverCompactHermitianJordan X Y
  have h : star (1/2:ℂ)=1/2 := by
    rw [one_div]
    change (starRingEnd ℂ) ((2:ℂ)⁻¹)=(2:ℂ)⁻¹
    simp only [map_inv₀,map_ofNat]
  simp only [crossoverCompactHermitianJordan,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,hX.eq,hY.eq,h,add_comm]

theorem trace_re_hermitian_triple_reverse {k : ℕ} (X Y Z : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    (X*Y*Z).trace.re=(Z*Y*X).trace.re := by
  have h : (X*Y*Z)ᴴ=Z*Y*X := by
    simp only [Matrix.conjTranspose_mul,hX.eq,hY.eq,hZ.eq,Matrix.mul_assoc]
  have ht := congrArg (fun A : M[k] ↦ A.trace.re) h
  simpa only [Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re] using ht

theorem trace_re_mul_crossoverCompactHermitianJordan_eq {k : ℕ} (X Y Z : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    (Z*crossoverCompactHermitianJordan X Y).trace.re=(X*Y*Z).trace.re := by
  have h₁ : (Z*(X*Y)).trace=(X*Y*Z).trace := Matrix.trace_mul_comm _ _
  have h₂ : (Z*(Y*X)).trace.re=(X*Y*Z).trace.re := by
    rw [← Matrix.mul_assoc]
    exact (trace_re_hermitian_triple_reverse X Y Z hX hY hZ).symm
  simp only [crossoverCompactHermitianJordan,Matrix.mul_smul,Matrix.mul_add,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul]
  norm_num [Complex.mul_re,Complex.add_re,Complex.div_re,Complex.div_im]
  rw [h₁,h₂]
  ring

theorem ginibreHilbertSchmidtSq_crossoverCompactHermitianJordan {k : ℕ} (X Y : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ginibreHilbertSchmidtSq (crossoverCompactHermitianJordan X Y) =
      (1/2:ℝ)*((X^2*Y^2).trace.re+((X*Y)^2).trace.re) := by
  have hJ := isHermitian_crossoverCompactHermitianJordan X Y hX hY
  have hSq : ((X*Y+Y*X)^2).trace=
      2*((X^2*Y^2).trace+((X*Y)^2).trace) := by
    have h₁ : (X*Y*(Y*X)).trace=(X^2*Y^2).trace := by
      rw [Matrix.trace_mul_comm (X*Y)]
      calc
        _ = (Y*(X^2*Y)).trace := by simp only [pow_two,Matrix.mul_assoc]
        _ = (X^2*Y^2).trace := by
          rw [Matrix.trace_mul_comm Y,Matrix.mul_assoc,← pow_two Y]
    have h₂ : (Y*X*(X*Y)).trace=(X^2*Y^2).trace := (Matrix.trace_mul_comm _ _).trans h₁
    have h₃ : (Y*X*(Y*X)).trace=((X*Y)^2).trace := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm Y,pow_two]
      simp only [Matrix.mul_assoc]
    simp only [pow_two (X*Y+Y*X),Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,h₁,h₂,h₃,pow_two (X*Y)]
    ring
  rw [ginibreHilbertSchmidtSq,hJ.eq,← pow_two]
  simp only [crossoverCompactHermitianJordan,smul_pow,Matrix.trace_smul,smul_eq_mul,hSq]
  rw [show (1/2:ℂ)^2=1/4 by norm_num]
  norm_num [Complex.mul_re,Complex.add_re,Complex.div_re,Complex.div_im]
  ring

theorem sum_sq_trace_re_crossoverCompactHermitianBasis_triple {k : ℕ} (X Y : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (∑ p,((X*Y*crossoverCompactHermitianBasis k p).trace.re)^2)=
      ginibreHilbertSchmidtSq (crossoverCompactHermitianJordan X Y) := by
  have h (p : Fin k×Fin k) : (crossoverCompactHermitianBasis k p).IsHermitian :=
    isHermitian_crossoverCompactFrobeniusCoordinates _
  simp_rw [← trace_re_mul_crossoverCompactHermitianJordan_eq X Y _ hX hY (h _)]
  exact sum_sq_trace_re_crossoverCompactHermitianBasis_mul _
    (isHermitian_crossoverCompactHermitianJordan X Y hX hY)

end NHBandPoisson
