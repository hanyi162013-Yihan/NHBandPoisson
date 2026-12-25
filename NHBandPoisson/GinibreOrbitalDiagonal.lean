module

public import NHBandPoisson.GinibreOrbitalInsertion

/-! Entrywise forms of the orbital exponent for diagonal microscopic sources. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem ginibre_star_mul_self_eq_normSq (x : ℂ) : star x*x=(‖x‖^2:ℂ) := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

theorem ginibreOrbitalExponent_diagonal (z : I → ℂ) (u : ComplexUnitary I) :
    ginibreOrbitalExponent (Matrix.diagonal z) u =
      (∑ j, ∑ i, (‖u.val i j‖^2:ℂ)*z i*star (z j))-(∑ j, (‖z j‖^2:ℂ)) := by
  rw [ginibreOrbitalExponent_eq_trace_sub,Matrix.diagonal_conjTranspose]
  have hN : (Matrix.diagonal (star z)*Matrix.diagonal z).trace =
      ∑ j, (‖z j‖^2:ℂ) := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    simp only [Pi.star_apply,ginibre_star_mul_self_eq_normSq]
  rw [hN]
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,← ginibre_star_mul_self_eq_normSq]
  change star (u.val i j)*z i*u.val i j*star (z j)=_

  ring

theorem ginibreOrbitalExponent_diagonal_re (z : I → ℂ) (u : ComplexUnitary I) :
    (ginibreOrbitalExponent (Matrix.diagonal z) u).re =
      -(∑ j, ∑ i, ‖(z i-z j)*u.val i j‖^2)/2 := by
  let D := Matrix.diagonal z
  let E := u.valᴴ*D*u.val-D
  have hU : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  have hUt : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have hF : ginibreComplexFrobeniusSq (u.val*E)=ginibreComplexFrobeniusSq E := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,ginibreComplexFrobeniusSq_eq_trace_re,
      Matrix.conjTranspose_mul,Matrix.mul_assoc Eᴴ u.valᴴ (u.val*E),
      ← Matrix.mul_assoc u.valᴴ u.val E,hUt,Matrix.one_mul]
  have hE : u.val*E=D*u.val-u.val*D := by
    unfold E
    rw [Matrix.mul_sub,← Matrix.mul_assoc u.val (u.valᴴ*D) u.val,
      ← Matrix.mul_assoc u.val u.valᴴ D,hU,Matrix.one_mul]
  have hEntry (i j : I) : (u.val*E) i j=(z i-z j)*u.val i j := by
    rw [hE,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    ring
  rw [ginibreOrbitalExponent_re]
  change -ginibreComplexFrobeniusSq E/2=_
  rw [← hF]
  simp only [ginibreComplexFrobeniusSq,hEntry]

theorem sum_norm_sq_ginibreUnitary_column (u : ComplexUnitary I) (j : I) :
    ∑ i, ‖u.val i j‖^2=1 := by
  have h : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have h' := congrArg (fun A : M ↦ (A j j).re) h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,ite_true,
    Complex.re_sum,ginibre_star_mul_self_eq_normSq,← Complex.ofReal_pow,Complex.ofReal_re,
      Complex.one_re] using h'

theorem sum_norm_sq_ginibreUnitary_row (u : ComplexUnitary I) (j : I) :
    ∑ i, ‖u.val j i‖^2=1 := by
  have h : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  have h' := congrArg (fun A : M ↦ (A j j).re) h
  have hh (x : ℂ) : x*star x=(‖x‖^2:ℂ) := by rw [mul_comm,ginibre_star_mul_self_eq_normSq]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,ite_true,
    Complex.re_sum,hh,← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] using h'

theorem ginibreOrbitalExponent_two (z : Fin 2 → ℂ) (u : ComplexUnitary (Fin 2)) :
    ginibreOrbitalExponent (Matrix.diagonal z) u =
      -((1-‖u.val 0 0‖^2:ℝ):ℂ)*((‖z 0-z 1‖^2:ℝ):ℂ) := by
  have h0 := sum_norm_sq_ginibreUnitary_column u 0
  have h1 := sum_norm_sq_ginibreUnitary_column u 1
  have h2 := sum_norm_sq_ginibreUnitary_row u 0
  simp only [Fin.sum_univ_two] at h0 h1 h2
  have h10 : ‖u.val 1 0‖^2=1-‖u.val 0 0‖^2 := by linarith
  have h01 : ‖u.val 0 1‖^2=1-‖u.val 0 0‖^2 := by linarith
  have h11 : ‖u.val 1 1‖^2=‖u.val 0 0‖^2 := by linarith
  have hc10 : (‖u.val 1 0‖^2:ℂ)=1-(‖u.val 0 0‖^2:ℂ) := by exact_mod_cast h10
  have hc01 : (‖u.val 0 1‖^2:ℂ)=1-(‖u.val 0 0‖^2:ℂ) := by exact_mod_cast h01
  have hc11 : (‖u.val 1 1‖^2:ℂ)=(‖u.val 0 0‖^2:ℂ) := by exact_mod_cast h11
  rw [ginibreOrbitalExponent_diagonal]
  simp only [Fin.sum_univ_two,hc10,hc01,hc11,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  rw [← ginibre_star_mul_self_eq_normSq (z 0-z 1),
    ← ginibre_star_mul_self_eq_normSq (z 0),← ginibre_star_mul_self_eq_normSq (z 1),star_sub]
  ring

end NHBandPoisson
