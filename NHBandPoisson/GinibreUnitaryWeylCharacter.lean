module

public import NHBandPoisson.GinibreWeylRemainderAlternant
public import NHBandPoisson.GinibreUnitaryWeylLaw

/-! The alternant character is a continuous class function, given by
an integer polynomial in characteristic coefficients and a determinant
power. Its alternant identity holds at repeated eigenvalues as well. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "χ" => (@fourier (2*Real.pi))

def ginibreUnitaryWeylCharacter (m : ℤ) (n : F → ℕ) (u : U) : ℂ :=
  u.val.det^m*(ginibreWeylRemainderMatrix u.val.charpoly n).det

theorem ginibreUnitaryWeylCharacter_eq_integerPolynomial (m : ℤ) (n : F → ℕ) (u : U) :
    ginibreUnitaryWeylCharacter m n u = u.val.det^m*
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i : F ↦ u.val.charpoly.coeff i.val)
        (ginibreUniversalWeylCharacter n) := by
  unfold ginibreUnitaryWeylCharacter
  rw [eval_ginibreUniversalWeylCharacter _ (Matrix.charpoly_monic _)]
  exact (Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin _)

theorem continuous_ginibreUnitaryWeylCharacter (m : ℤ) (n : F → ℕ) :
    Continuous (ginibreUnitaryWeylCharacter m n) := by
  change Continuous (fun u : U ↦ ginibreUnitaryWeylCharacter m n u)
  simp_rw [ginibreUnitaryWeylCharacter_eq_integerPolynomial,MvPolynomial.eval₂_eq_eval_map]
  have hD : Continuous (fun u : U ↦ u.val.det) := continuous_subtype_val.matrix_det
  exact (hD.zpow₀ m (fun u ↦ Or.inl (Matrix.UnitaryGroup.det_isUnit u).ne_zero)).mul
    ((MvPolynomial.continuous_eval _).comp (continuous_pi fun i ↦
      (continuous_charpoly_coeff i.val).comp continuous_subtype_val))

private theorem det_charpoly_ginibreUnitary_conj (u v : U) :
    (u*v*u⁻¹).val.det=v.val.det ∧ (u*v*u⁻¹).val.charpoly=v.val.charpoly := by
  have hD : u.valᴴ*u.val=1 := complexUnitary_conjTranspose_mul u
  change (u.val*v.val*u.valᴴ).det=v.val.det ∧ (u.val*v.val*u.valᴴ).charpoly=v.val.charpoly
  constructor
  · rw [Matrix.det_mul,Matrix.det_mul,mul_comm (u.val.det*v.val.det),← mul_assoc,← Matrix.det_mul,hD,
      Matrix.det_one,one_mul]
  · rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hD,Matrix.one_mul]

theorem ginibreUnitaryWeylCharacter_conj (m : ℤ) (n : F → ℕ) (u v : U) :
    ginibreUnitaryWeylCharacter m n (u*v*u⁻¹) = ginibreUnitaryWeylCharacter m n v := by
  obtain ⟨hD,hC⟩ := det_charpoly_ginibreUnitary_conj u v
  unfold ginibreUnitaryWeylCharacter
  rw [hD,hC]

theorem ginibreWeylAlternant_eq_character_mul_denominator (m : ℤ) (n : F → ℕ) (x : F → A) :
    ginibreWeylAlternant (fun i ↦ m+(n i:ℤ)) x =
      (Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det *
        ginibreUnitaryWeylCharacter m n (ginibreAngleDiagonalUnitary x) := by
  let z (i : F) := (AddCircle.toCircle (x i):ℂ)
  let V := ginibreAngleDiagonalUnitary x
  let p := V.val.charpoly
  have hz (i : F) : z i≠0 := by
    intro h
    have he := Circle.norm_coe (AddCircle.toCircle (x i))
    change ‖z i‖=1 at he
    rw [h,norm_zero] at he
    exact zero_ne_one he
  have hp : p = ∏ i, (X-C (z i)) := Matrix.charpoly_diagonal z
  have hpRoot (i : F) : p.IsRoot (z i) := by
    rw [hp,Polynomial.IsRoot,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlt : (Matrix.of fun i j ↦ χ (m+(n j:ℤ)) (x i)) =
      Matrix.diagonal (fun i ↦ z i^m)*(Matrix.of fun i j ↦ z i^n j) := by
    ext i j
    rw [Matrix.of_apply,Matrix.diagonal_mul,Matrix.of_apply]
    rw [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow]
    change z i^(m+(n j:ℤ))=_
    rw [zpow_add₀ (hz i),zpow_natCast]
  have hPow (z : F → ℂ) : (∏ i, z i^m)=(∏ i, z i)^m := by
    simp only [Finset.prod_zpow]
  unfold ginibreWeylAlternant
  rw [hAlt,Matrix.det_mul,Matrix.det_diagonal,hPow,
    det_ginibrePowerEvaluation_eq_vandermonde_mul_remainders p (Matrix.charpoly_monic _)
      ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin _)) z hpRoot n]
  change _ = (Matrix.vandermonde z).det*ginibreUnitaryWeylCharacter m n V
  unfold ginibreUnitaryWeylCharacter p
  change _ = (Matrix.vandermonde z).det*((Matrix.diagonal z).det^m*
    (ginibreWeylRemainderMatrix V.val.charpoly n).det)
  rw [Matrix.det_diagonal]
  ac_rfl

end NHBandPoisson
