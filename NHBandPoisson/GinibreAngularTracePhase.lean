module

public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The determinant records the trace phase of an exponential
increment. A common small chart fixes the integer winding to zero. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem det_exp_I_smul_ginibreHermitian (H : M) (hH : H.IsHermitian) :
    (NormedSpace.exp (Complex.I • H)).det=Complex.exp (Complex.I*H.trace) := by
  let U := hH.eigenvectorUnitary.val
  let v (i : I) : ℂ := hH.eigenvalues i
  let D := Matrix.diagonal v
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hU' : Uᴴ*U=1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hInv : U⁻¹=Uᴴ := Matrix.inv_eq_right_inv hU
  have hUnit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hU)
  have hSp : H=U*D*Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,Unitary.coe_star,
      Matrix.star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal,U,D,v] using hH.spectral_theorem
  have hTrace : H.trace = ∑ i, v i := by
    rw [hSp,Matrix.trace_mul_cycle,hU',Matrix.one_mul]
    exact Matrix.trace_diagonal v
  have hScale : Complex.I • H=U*Matrix.diagonal (fun i ↦ Complex.I*v i)*U⁻¹ := by
    rw [hSp,hInv,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
    rfl
  rw [hScale,Matrix.exp_conj _ _ hUnit,Matrix.exp_diagonal,Matrix.det_mul,Matrix.det_mul,
    hInv,mul_right_comm,← Matrix.det_mul,hU,Matrix.det_one,one_mul,Matrix.det_diagonal,hTrace,
    Finset.mul_sum,Complex.exp_sum]
  simp only [Pi.coe_exp,Complex.exp_eq_exp_ℂ]

omit [DecidableEq I] in
theorem ginibreHermitian_trace_im_eq_zero (H : M) (hH : H.IsHermitian) : H.trace.im=0 := by
  have h := Matrix.trace_conjTranspose H
  rw [hH.eq] at h
  have he := congrArg Complex.im h
  change H.trace.im=(conj H.trace).im at he
  rw [Complex.conj_im] at he
  linarith only [he]

theorem det_exp_I_smul_ginibreHermitian_eq_circle (H : M) (hH : H.IsHermitian) :
    (NormedSpace.exp (Complex.I • H)).det=(Circle.exp H.trace.re:ℂ) := by
  have h : H.trace=(H.trace.re:ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact ginibreHermitian_trace_im_eq_zero H hH)
  rw [det_exp_I_smul_ginibreHermitian H hH]
  change Complex.exp (Complex.I*H.trace)=Complex.exp ((H.trace.re:ℂ)*Complex.I)
  exact congrArg Complex.exp ((congrArg (fun z ↦ Complex.I*z) h).trans (mul_comm _ _))

theorem exists_ginibreAngularTraceWinding {J : Type*} [Fintype J]
    (next : J ≃ J) (U : J → M) (Y : J → M)
    (hU : ∀ j, IsUnit (U j).det) (hY : ∀ j, (Y j).IsHermitian)
    (hEdge : ∀ j, NormedSpace.exp (Complex.I • Y j)=(U j)⁻¹*U (next j)) :
    ∃ m : ℤ, (∑ j, (Y j).trace.re)=(m:ℝ)*(2*Real.pi) := by
  let θ (j : J) := (Y j).trace.re
  have hDet (j : J) : (Circle.exp (θ j):ℂ)=((U j).det)⁻¹*(U (next j)).det := by
    rw [← det_exp_I_smul_ginibreHermitian_eq_circle (Y j) (hY j),hEdge,Matrix.det_mul,
      Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  have hProd : (∏ j, (Circle.exp (θ j):ℂ))=1 := by
    simp_rw [hDet]
    rw [Finset.prod_mul_distrib,next.prod_comp (fun j ↦ (U j).det),Finset.prod_inv_distrib]
    apply inv_mul_cancel₀
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hU j).ne_zero
  apply Circle.exp_eq_one.mp
  apply Subtype.ext
  change (Circle.exp (∑ j, θ j):ℂ)=1
  rw [Circle.coe_exp,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simpa only [Circle.coe_exp] using hProd

theorem sum_ginibreAngularTrace_eq_zero_of_commonChart {J : Type*} [Fintype J]
    (next : J ≃ J) (U H Y : J → M) (hH : ∀ j, (H j).IsHermitian)
    (hY : ∀ j, (Y j).IsHermitian)
    (hSite : ∀ j, NormedSpace.exp (Complex.I • H j)=U j)
    (hEdge : ∀ j, NormedSpace.exp (Complex.I • Y j)=(U j)⁻¹*U (next j))
    (hSmall : ∀ j, |(Y j).trace.re-((H (next j)).trace.re-(H j).trace.re)|<2*Real.pi) :
    (∑ j, (Y j).trace.re)=0 := by
  let φ (j : J) := (H j).trace.re
  let θ (j : J) := (Y j).trace.re
  have hU (j : J) : (U j).det=(Circle.exp (φ j):ℂ) := by
    rw [← hSite]
    exact det_exp_I_smul_ginibreHermitian_eq_circle _ (hH j)
  have hStep (j : J) : θ j=φ (next j)-φ j := by
    have hEq : Circle.exp (θ j)=Circle.exp (φ (next j)-φ j) := by
      apply Subtype.ext
      rw [show θ j=(Y j).trace.re from rfl,← det_exp_I_smul_ginibreHermitian_eq_circle _ (hY j),
        hEdge,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,hU,hU]
      simp only [Circle.coe_exp,Complex.ofReal_sub,sub_mul,Complex.exp_sub,div_eq_mul_inv]
      rw [mul_comm]
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hEq
    have hs := hSmall j
    change |θ j-(φ (next j)-φ j)|<2*Real.pi at hs
    have he : θ j-(φ (next j)-φ j)=(m:ℝ)*(2*Real.pi) := by linarith only [hm]
    rw [he,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hs
    have hm₀ : |(m:ℝ)|<1 := (mul_lt_mul_iff_of_pos_right (by positivity : 0<2*Real.pi)).mp
      (by simpa only [one_mul] using hs)
    have hz : m=0 := by
      have h : (-1:ℤ)<m ∧ m<1 := by exact_mod_cast (abs_lt.mp hm₀)
      omega
    simpa only [hz,Int.cast_zero,zero_mul,add_zero] using hm
  change (∑ j, θ j)=0
  simp_rw [hStep]
  rw [Finset.sum_sub_distrib,next.sum_comp φ,sub_self]

theorem sum_ginibreAngularTrace_eq_zero_of_traceBounds {J : Type*} [Fintype J]
    (next : J ≃ J) (U H Y : J → M) (hH : ∀ j, (H j).IsHermitian)
    (hY : ∀ j, (Y j).IsHermitian)
    (hSite : ∀ j, NormedSpace.exp (Complex.I • H j)=U j)
    (hEdge : ∀ j, NormedSpace.exp (Complex.I • Y j)=(U j)⁻¹*U (next j))
    (hHsmall : ∀ j, |(H j).trace.re|≤Real.pi/2) (hYsmall : ∀ j, |(Y j).trace.re|≤Real.pi/2) :
    (∑ j, (Y j).trace.re)=0 := by
  apply sum_ginibreAngularTrace_eq_zero_of_commonChart next U H Y hH hY hSite hEdge
  intro j
  have h := (abs_sub _ _).trans (add_le_add (hYsmall j)
    ((abs_sub _ _).trans (add_le_add (hHsmall (next j)) (hHsmall j))))
  linarith only [h,Real.pi_pos]

end NHBandPoisson
