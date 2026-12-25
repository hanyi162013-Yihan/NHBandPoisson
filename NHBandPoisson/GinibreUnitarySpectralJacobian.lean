module

public import NHBandPoisson.GinibreUnitaryWrapVandermonde
public import NHBandPoisson.HermitianMatrixCoordinates
public import Mathlib.LinearAlgebra.Complex.Determinant

/-! In Hermitian tangent coordinates, the eigenangle directions have
unit Jacobian and the off-diagonal conjugation directions have one
complex multiplier for each pair of eigenvalues. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def ginibreUnitarySpectralTangent {k : ℕ} (z : Fin k → ℂ) :
    HermitianMatrixCoordinates k →ₗ[ℝ] HermitianMatrixCoordinates k :=
  LinearMap.id.prodMap ((Matrix.diagonal (fun p : FlagLowerEntry k ↦
    star (z p.1)*z p.2.val-1)).toLin'.restrictScalars ℝ)

private theorem ginibreSpectral_conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) :
    star z*z = 1 := by
  rw [Complex.star_def,Complex.conj_mul',hz]
  norm_num

theorem ginibreUnitarySpectralTangent_eq_readout {k : ℕ} {z : Fin k → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) (x : HermitianMatrixCoordinates k) :
    ginibreUnitarySpectralTangent z x =
      hermitianMatrixReadout (Matrix.diagonal (fun i ↦ (x.1 i : ℂ)) +
        (Matrix.diagonal (fun i ↦ star (z i)) * hermitianMatrixOfCoordinates x *
          Matrix.diagonal z - hermitianMatrixOfCoordinates x)) := by
  apply Prod.ext
  · funext i
    change x.1 i = _
    rw [hermitianMatrixReadout_add]
    change x.1 i = (Matrix.diagonal (fun j ↦ (x.1 j : ℂ)) i i).re +
      (((Matrix.diagonal (fun j ↦ star (z j)) * hermitianMatrixOfCoordinates x *
          Matrix.diagonal z - hermitianMatrixOfCoordinates x) i i).re)
    rw [Matrix.diagonal_apply_eq,Complex.ofReal_re,Matrix.sub_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,hermitianMatrixOfCoordinates_diag,mul_right_comm,
      ginibreSpectral_conj_mul_self (hz i),one_mul,sub_self,Complex.zero_re,add_zero]
  · funext p
    change ((Matrix.diagonal (fun q : FlagLowerEntry k ↦
      star (z q.1)*z q.2.val-1))*ᵥ x.2) p = _
    rw [Matrix.mulVec_diagonal]
    change (star (z p.1)*z p.2.val-1)*x.2 p =
      (Matrix.diagonal (fun i ↦ (x.1 i : ℂ)) +
        (Matrix.diagonal (fun i ↦ star (z i)) * hermitianMatrixOfCoordinates x *
          Matrix.diagonal z - hermitianMatrixOfCoordinates x)) p.1 p.2.val
    rw [Matrix.add_apply,Matrix.diagonal_apply_ne _ p.2.property.ne,zero_add,Matrix.sub_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,hermitianMatrixOfCoordinates_above x p.2.property]
    ring

theorem det_ginibreUnitarySpectralTangent {k : ℕ} {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    (ginibreUnitarySpectralTangent z).det = ‖(Matrix.vandermonde z).det‖^2 := by
  rw [ginibreUnitarySpectralTangent,LinearMap.det_prodMap,LinearMap.det_id,one_mul,
    LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_eq]
  change Complex.normSq _ = _
  rw [Complex.normSq_eq_norm_sq,Matrix.det_diagonal,det_ginibreVandermonde_pairs]
  congr 1
  simp only [norm_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← ginibreSpectral_conj_mul_self (hz p.1),← mul_sub,norm_mul,norm_star,hz p.1,one_mul]

theorem det_ginibreUnitarySpectralTangent_exp {k : ℕ} (θ : Fin k → ℝ) :
    (ginibreUnitarySpectralTangent (fun i ↦ Complex.exp (Complex.I*(θ i:ℂ)))).det =
      ‖(Matrix.vandermonde (fun i ↦ (θ i:ℂ))).det‖^2 * (ginibreUnitaryWrapSinc θ)^2 := by
  rw [det_ginibreUnitarySpectralTangent (fun i ↦ Complex.norm_exp_I_mul_ofReal (θ i)),
    norm_det_ginibreUnitaryEigenangle_vandermonde,mul_pow,sq_abs]

end NHBandPoisson
