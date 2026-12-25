module

public import NHBandPoisson.GinibreUnitaryWrapSinc
public import Mathlib.LinearAlgebra.Vandermonde

/-! The circular Vandermonde factors into the real Vandermonde and
the positive-root sinc product, including at collisions. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem norm_ginibreUnitaryEigenangle_exp_sub (a b : ℝ) :
    ‖Complex.exp (Complex.I*(b:ℂ))-Complex.exp (Complex.I*(a:ℂ))‖ =
      |b-a| * |Real.sinc ((b-a)/2)| := by
  let x := b-a
  have he : (b:ℂ) = (a:ℂ)+(x:ℂ) := by unfold x; push_cast; ring
  have hE : Complex.exp (Complex.I*(b:ℂ))-Complex.exp (Complex.I*(a:ℂ)) =
      Complex.exp (Complex.I*(a:ℂ))*(Complex.exp (Complex.I*(x:ℂ))-1) := by
    conv_lhs => rw [he,mul_add,Complex.exp_add]
    rw [mul_sub,mul_one]
  rw [hE,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : 2*Real.sin (x/2)=x*Real.sinc (x/2) := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
      field_simp [hx]
  rw [hs,Real.norm_eq_abs,abs_mul]

theorem det_ginibreVandermonde_pairs {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) :
    (Matrix.vandermonde v).det = ∏ p : FlagLowerEntry k, (v p.2.val-v p.1) := by
  rw [Matrix.det_vandermonde,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Finset.prod_subtype (Finset.Ioi i) (fun j ↦ Finset.mem_Ioi) (fun j ↦ v j-v i)

theorem norm_det_ginibreUnitaryEigenangle_vandermonde {k : ℕ} (θ : Fin k → ℝ) :
    ‖(Matrix.vandermonde (fun i ↦ Complex.exp (Complex.I*(θ i:ℂ)))).det‖ =
      ‖(Matrix.vandermonde (fun i ↦ (θ i:ℂ))).det‖*|ginibreUnitaryWrapSinc θ| := by
  simp only [det_ginibreVandermonde_pairs,norm_prod,ginibreUnitaryWrapSinc,Finset.abs_prod,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_ginibreUnitaryEigenangle_exp_sub]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [show (θ p.2.val-θ p.1)/2 = -((θ p.1-θ p.2.val)/2) by ring,Real.sinc_neg]

end NHBandPoisson
