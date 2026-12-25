module

public import NHBandPoisson.AdjugatePinnedMass
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Algebraic identities for the volume of a linear matrix constraint
in coordinates that distinguish its pivots from the free entries. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def constraintPivotMatrix (P : Matrix I I ℂ) (Q : Matrix I J ℂ) : Matrix I (I⊕J) ℂ :=
  Matrix.of fun i j ↦ j.elim (P i) (Q i)

def constraintKernelGraph (B : Matrix I J ℂ) : Matrix (I⊕J) J ℂ :=
  Matrix.of fun i j ↦ i.elim (fun k ↦ -B k j) (fun k ↦ (1:Matrix J J ℂ) k j)

theorem constraintPivotMatrix_mul_star (P : Matrix I I ℂ) (Q : Matrix I J ℂ) :
    constraintPivotMatrix P Q*(constraintPivotMatrix P Q)ᴴ=P*Pᴴ+Q*Qᴴ := by
  ext i j
  simp [constraintPivotMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type]

theorem star_mul_constraintKernelGraph (B : Matrix I J ℂ) :
    (constraintKernelGraph B)ᴴ*constraintKernelGraph B=1+Bᴴ*B := by
  have h (i j : J) :
      ((constraintKernelGraph B)ᴴ*constraintKernelGraph B) i j =
        (Bᴴ*B) i j+(((1:Matrix J J ℂ)ᴴ*(1:Matrix J J ℂ)):Matrix J J ℂ) i j := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,
      constraintKernelGraph,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,star_neg,neg_mul_neg]
  ext i j
  rw [h,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.add_apply,add_comm]

theorem det_constraintGram_eq_pivot_sq_mul_kernelGram (P : Matrix I I ℂ) (B : Matrix I J ℂ) :
    (constraintPivotMatrix P (P*B)*(constraintPivotMatrix P (P*B))ᴴ).det =
      ((‖P.det‖^2:ℝ):ℂ)*((constraintKernelGraph B)ᴴ*constraintKernelGraph B).det := by
  rw [constraintPivotMatrix_mul_star,star_mul_constraintKernelGraph]
  have h : P*Pᴴ+(P*B)*(P*B)ᴴ=P*(1+B*Bᴴ)*Pᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one_add_mul_comm B Bᴴ]
  change P.det*(1+Bᴴ*B).det*conj P.det=_
  rw [mul_right_comm,Complex.mul_conj',Complex.ofReal_pow]

theorem constraintKernelGraph_mul_eq_zero (P : Matrix I I ℂ) (B : Matrix I J ℂ) :
    constraintPivotMatrix P (P*B)*constraintKernelGraph B=0 := by
  have h (i : I) (j : J) :
      (constraintPivotMatrix P (P*B)*constraintKernelGraph B) i j =
        -(P*B) i j+((P*B)*(1:Matrix J J ℂ)) i j := by
    simp [constraintPivotMatrix,constraintKernelGraph,Matrix.mul_apply,Fintype.sum_sum_type]
  ext i j
  rw [h,Matrix.mul_one,neg_add_cancel,Matrix.zero_apply]

omit [Fintype J] [DecidableEq J] in
theorem trace_adjugate_unitary_conjugation (G U : Matrix I I ℂ) (hU : Uᴴ*U=1) :
    (U*G*Uᴴ).adjugate.trace=G.adjugate.trace := by
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc,← Matrix.adjugate_mul_distrib,hU,Matrix.adjugate_one,Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
theorem adjugate_diag_mul_unitKernelMass (G : Matrix I I ℂ) (hG : G.IsHermitian)
    (v : I → ℂ) (i : I) (hi : v i≠0) (hv : G*ᵥv=0) :
    G.adjugate i i * ((∑ j, ‖v j‖^2 : ℝ):ℂ)=
      G.adjugate.trace * ((‖v i‖^2:ℝ):ℂ) := by
  let r := (v i)⁻¹ • v
  have hr : r i=1 := by simp [r,Pi.smul_apply,smul_eq_mul,hi]
  have hR : G*ᵥr=0 := by rw [Matrix.mulVec_smul,hv,smul_zero]
  have hAdj := hG.adjugate
  have hSelf : conj (G.adjugate i i)=G.adjugate i i := hAdj.apply i i
  have hOuter (j : I) : G.adjugate j j=(r j*conj (r j))*G.adjugate i i := by
    rw [adjugate_apply_eq_pinned_outer G r i hR hr j j,← hAdj.apply i j,
      adjugate_apply_eq_pinned_outer G r i hR hr j i]
    change r j*conj (r j*G.adjugate i i)=_
    rw [map_mul,hSelf,mul_assoc]
  unfold Matrix.trace
  rw [Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change G.adjugate i i*((‖v j‖^2:ℝ):ℂ)=G.adjugate j j*((‖v i‖^2:ℝ):ℂ)
  have hb : ‖r j‖^2*‖v i‖^2=‖v j‖^2 := by
    change ‖(v i)⁻¹*v j‖^2*‖v i‖^2=_
    rw [norm_mul,norm_inv]
    field_simp [norm_ne_zero_iff.mpr hi]
  have hbC := congrArg Complex.ofReal hb
  rw [Complex.ofReal_mul] at hbC
  rw [hOuter j,Complex.mul_conj',← Complex.ofReal_pow,← hbC]
  ring

end NHBandPoisson
