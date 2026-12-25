module

public import NHBandPoisson.GinibreOrbitalComplexHCIZ
public import NHBandPoisson.GinibreOrbitalInsertion
public import NHBandPoisson.RingGinibreLimitFromCorrelations

/-! The normalized HCIZ integral has the exact Ginibre correlation determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n
local notation "M" => Matrix I I ℂ

theorem det_ginibreVandermonde_conj (z : I → ℂ) :
    (Matrix.vandermonde (fun i ↦ conj (z i))).det = conj (Matrix.vandermonde z).det := by
  change _ = Complex.conjAe.toRingEquiv.toRingHom ((Matrix.vandermonde z).det)
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply]

theorem ginibreVandermonde_mul_conj (z : I → ℂ) :
    (Matrix.vandermonde z).det*(Matrix.vandermonde (fun i ↦ conj (z i))).det =
      (squaredVandermonde z:ℂ) := by
  rw [det_ginibreVandermonde_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem trace_ginibreDiagonal_conj_mul (z : I → ℂ) :
    ((Matrix.diagonal z)ᴴ*Matrix.diagonal z).trace=((∑ i, ‖z i‖^2:ℝ):ℂ) := by
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem integral_ginibreOrbitalInsertion_eq_complex (z : I → ℂ) :
    (∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar I) =
      Complex.exp (-((∑ i, ‖z i‖^2:ℝ):ℂ)) *
        ginibreOrbitalComplexIntegral z (fun i ↦ conj (z i)) := by
  have hD : (Matrix.diagonal z)ᴴ=Matrix.diagonal (fun i ↦ conj (z i)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  have hE (u : ComplexUnitary I) : ginibreOrbitalInsertion (Matrix.diagonal z) u =
      Complex.exp (-((∑ i, ‖z i‖^2:ℝ):ℂ)) *
        Complex.exp (ginibrePairedOrbitalExponent z (fun i ↦ conj (z i)) u) := by
    rw [ginibreOrbitalInsertion,ginibreOrbitalExponent_eq_trace_sub,trace_ginibreDiagonal_conj_mul,hD,
      ginibrePairedOrbitalExponent,sub_eq_add_neg,Complex.exp_add,mul_comm]
  simp_rw [hE]
  rw [integral_const_mul,ginibreOrbitalComplexIntegral]

theorem det_ginibreKernelMatrix_exp (z : I → ℂ) :
    (ginibreKernelMatrix z).det =
      (Complex.exp (-((∑ i, ‖z i‖^2:ℝ):ℂ))/(Real.pi:ℂ)^n) *
        (ginibreOrbitalExpComplexMatrix z (fun i ↦ conj (z i))).det := by
  let w (i : I) := (ginibreGaussianWeight (z i):ℂ)
  let E := ginibreOrbitalExpComplexMatrix z (fun i ↦ conj (z i))
  have hK : ginibreKernelMatrix z = Matrix.diagonal w*E*Matrix.diagonal w := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,ginibreKernelMatrix,Matrix.of_apply,ginibreKernel]
    change w i*w j*Complex.exp (z i*conj (z j))=w i*Complex.exp (conj (z j)*z i)*w j
    rw [mul_comm (conj (z j)) (z i)]
    ring
  have hW (i : I) : w i^2 = (Real.exp (-‖z i‖^2):ℂ)/(Real.pi:ℂ) := by
    have h : ginibreGaussianWeight (z i)^2 = Real.exp (-‖z i‖^2)/Real.pi := by
      rw [ginibreGaussianWeight,div_pow,Real.sq_sqrt Real.pi_pos.le,← Real.exp_nat_mul]
      congr 2
      ring
    unfold w
    exact_mod_cast h
  have hProd : (∏ i, w i)^2=Complex.exp (-((∑ i, ‖z i‖^2:ℝ):ℂ))/(Real.pi:ℂ)^n := by
    rw [← Finset.prod_pow]
    simp_rw [hW]
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    simp_rw [Complex.ofReal_exp]
    rw [← Complex.exp_sum]
    congr 2
    push_cast
    exact Finset.sum_neg_distrib _
  rw [hK,Matrix.det_mul,Matrix.det_mul]
  simp only [Matrix.det_diagonal]
  rw [← hProd]
  ring

def ginibreOrbitalCorrelationConstant (n : ℕ) : ℝ :=
  Real.pi^n * ∏ j : Fin n, (j.val.factorial:ℝ)

theorem ginibreOrbitalCorrelationConstant_pos (n : ℕ) :
    0<ginibreOrbitalCorrelationConstant n := by
  unfold ginibreOrbitalCorrelationConstant
  exact mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun j _ ↦ by exact_mod_cast Nat.factorial_pos j.val)

theorem integral_ginibreOrbitalInsertion_mul_squaredVandermonde (z : I → ℂ) :
    (∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar I)*(squaredVandermonde z:ℂ) =
      (ginibreOrbitalCorrelationConstant n:ℂ)*(ginibreKernelMatrix z).det := by
  rw [integral_ginibreOrbitalInsertion_eq_complex,← ginibreVandermonde_mul_conj,mul_assoc,
    ginibreOrbitalComplexHCIZ,det_ginibreKernelMatrix_exp]
  unfold ginibreOrbitalCorrelationConstant
  push_cast
  have hπ : (Real.pi:ℂ)^n≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [hπ]

theorem integral_ginibreOrbitalInsertion_eq_dividedFactorialDensity (z : I → ℂ)
    (hz : Function.Injective z) :
    (∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar I) =
      ((ginibreOrbitalCorrelationConstant n*(ginibreFactorialDensity z/squaredVandermonde z):ℝ):ℂ) := by
  have hV : (squaredVandermonde z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)))
  have hK : ((ginibreKernelMatrix z).det.re:ℂ)=(ginibreKernelMatrix z).det := by
    apply Complex.conj_eq_iff_re.mp
    have h := congrArg Matrix.det (ginibreKernelMatrix_posSemidef z).isHermitian.eq
    rw [Matrix.det_conjTranspose,Complex.star_def] at h
    exact h
  push_cast
  rw [ginibreFactorialDensity,hK,← mul_div_assoc]
  exact (eq_div_iff hV).mpr (integral_ginibreOrbitalInsertion_mul_squaredVandermonde z)

end NHBandPoisson
