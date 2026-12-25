module

public import NHBandPoisson.CrossoverRowMinorSum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Nat.Choose.Bounds

/-! Bounds for the coefficients of the mixed-source Schur determinant. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
/-- A bound for each grade from the row sums of the inverse and a
uniform bound for the corresponding source minors. The contribution
of the correction to the inverse is bounded using its rank. -/
theorem norm_coeff_det_one_add_mul_le {J : Type*} [Fintype J] [LinearOrder J]
    {p r : ℕ} (A B : Matrix J J ℂ) (U : Matrix J (Fin r) ℂ) (V : Matrix (Fin r) J ℂ)
    {C D M : ℝ} (hC : 0≤C) (hD : 1≤D) (hM : 0≤M)
    (hA : ∀ i, (∑ j,‖A i j‖)≤C) (hUV : ∀ i, (∑ j,‖(U*V) i j‖)≤C*D)
    (hB : ∀ (s t : {s : Finset J // s.card=p}),
      ‖(B.submatrix (t.val.orderEmbOfFin t.property) (s.val.orderEmbOfFin s.property)).det‖≤M) :
    ‖(Matrix.det (1+(X : ℂ[X]) • (((A+U*V)*B).map Polynomial.C))).coeff p‖ ≤
      (2*C)^p*D^r*M*((Fintype.card J:ℝ)^p/(p.factorial:ℝ)) := by
  classical
  let S := {s : Finset J // s.card=p}
  let e (s : S) := s.val.orderEmbOfFin s.property
  let T := (Finset.univ : Finset J).powersetCard p
  let Q := (A+U*V)*B
  let K := (2*C)^p*D^r*M
  have hK : 0≤K := by positivity
  have hPrincipal (s : Finset J) (hs : s∈T) :
      ‖(Q.submatrix (Subtype.val : s → J) Subtype.val).det‖≤K := by
    have hCard : s.card=p := (Finset.mem_powersetCard.mp hs).2
    let t : S := ⟨s,hCard⟩
    let f := (s.orderIsoOfFin hCard).toEquiv
    let A' : Matrix (Fin p) J ℂ := A.submatrix (e t) id
    let U' : Matrix (Fin p) (Fin r) ℂ := U.submatrix (e t) id
    let B' : Matrix J (Fin p) ℂ := B.submatrix id (e t)
    have hQ : Q.submatrix (e t) (e t)=(A'+U'*V)*B' := by
      unfold Q A' U' B'
      rw [Matrix.submatrix_mul (A+U*V) B (e t) id (e t) Function.bijective_id]
      congr 1
    have hReindex : (Q.submatrix (Subtype.val : s → J) Subtype.val).det =
        (Q.submatrix (e t) (e t)).det :=
      (Matrix.det_submatrix_equiv_self f (Q.submatrix Subtype.val Subtype.val)).symm
    have hU' (i : Fin p) : (∑ j,‖(U'*V) i j‖)≤C*D := by
      unfold U'
      change (∑ j,‖(U.submatrix (e t) id * V.submatrix id id) i j‖)≤C*D
      rw [← Matrix.submatrix_mul U V (e t) id id Function.bijective_id]
      exact hUV (e t i)
    rw [hReindex,hQ,det_mul_eq_sum_orderedMinors]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ ∑ v : S,‖((A'+U'*V).submatrix id (e v)).det‖*M := by
        exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hB t v) (norm_nonneg _)
      _ = (∑ v : S,‖((A'+U'*V).submatrix id (e v)).det‖)*M := (Finset.sum_mul ..).symm
      _ ≤ K := mul_le_mul_of_nonneg_right
        (sum_norm_det_columnMinors_add_factor_le A' U' V hC hD (fun i ↦ hA (e t i)) hU') hM
  change ‖(Matrix.det (1+(X : ℂ[X]) • Q.map Polynomial.C)).coeff p‖≤_
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ T,K := Finset.sum_le_sum hPrincipal
    _ = K*((Fintype.card J).choose p:ℝ) := by
      simp only [T,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div p (Fintype.card J)) hK

end NHBandPoisson
