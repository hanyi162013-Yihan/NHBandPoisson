module

public import NHBandPoisson.CrossoverRankOneCanonicalGrade

/-! A bounded spatial source multiplies one factor per selected
causal entry in a nonzero rank-one staircase minor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J⊕J

def crossoverRankOneSpatialCutStaircase (x : Fin l→ℝ) (z : J→ℂ) : Matrix J J ℂ :=
  Matrix.diagonal z*crossoverRankOneCutStaircase x 1

def crossoverRankOneSpatialGaugedCutStaircase (x : Fin l→ℝ) (y : J→ℝ) (z : J→ℂ) :
    Matrix I I ℂ :=
  let u := crossoverRankOneAngularScalar y
  Matrix.diagonal (Sum.elim (fun _ ↦ 1) u)*
    ginibreResidualOffDiagonal (crossoverRankOneSpatialCutStaircase x z)*
      Matrix.diagonal (Sum.elim (star ∘ u) (fun _ ↦ 1))

theorem crossoverRankOneSpatialGaugedCutStaircase_const (x : Fin l→ℝ) (y : J→ℝ) (z : ℂ) :
    crossoverRankOneSpatialGaugedCutStaircase x y (fun _ ↦ z)=
      crossoverRankOneGaugedCutStaircase x y z := by
  have h : crossoverRankOneSpatialCutStaircase x (fun _ ↦ z)=crossoverRankOneCutStaircase x z := by
    ext i j
    simp only [crossoverRankOneSpatialCutStaircase, Matrix.diagonal_mul, crossoverRankOneCutStaircase, one_mul]
    ring
  simp only [crossoverRankOneSpatialGaugedCutStaircase, crossoverRankOneGaugedCutStaircase, h]

private theorem crossoverResidualOffDiagonal_diagonal_mul {K₀ : Type*}
    [Fintype K₀] [DecidableEq K₀] (z : K₀→ℂ) (A : Matrix K₀ K₀ ℂ) :
    ginibreResidualOffDiagonal (Matrix.diagonal z*A) =
      Matrix.diagonal (Sum.elim z (fun _ ↦ 1))*ginibreResidualOffDiagonal A*
        Matrix.diagonal (Sum.elim (star ∘ z) (fun _ ↦ 1)) := by
  ext (i|i) (j|j) <;>
    simp [ginibreResidualOffDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, mul_comm]

private theorem prod_crossoverSpatialGauge_le {α : Type*} [Fintype α]
    (P : α→Prop) [DecidablePred P] (u : α→ℂ) {K : ℝ}
    (hu : ∀ i, ‖u i‖ ≤ if P i then K else 1) :
    (∏ i, ‖u i‖) ≤ K^(Fintype.card {i // P i}) := by
  calc
    _ ≤ ∏ i, if P i then K else 1 := Finset.prod_le_prod₀
      (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)
    _ = _ := by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Fintype.card_subtype]

set_option maxHeartbeats 1600000 in
theorem norm_det_submatrix_crossoverResidualOffDiagonal_diagonal_mul_le
    {K₀ α : Type*} [Fintype K₀] [DecidableEq K₀] [Fintype α] [DecidableEq α]
    (z : K₀→ℂ) (A : Matrix K₀ K₀ ℂ) (r c : α→K₀⊕K₀)
    {K : ℝ} (hK : 0≤K) (hz : ∀ i, ‖z i‖≤K) :
    ‖((ginibreResidualOffDiagonal (Matrix.diagonal z*A)).submatrix r c).det‖≤
      K^(Fintype.card α)*‖((ginibreResidualOffDiagonal A).submatrix r c).det‖ := by
  classical
  let M := (ginibreResidualOffDiagonal A).submatrix r c
  let u (i : α) := Sum.elim z (fun _ ↦ (1:ℂ)) (r i)
  let v (i : α) := Sum.elim (star ∘ z) (fun _ ↦ (1:ℂ)) (c i)
  have hEq : (ginibreResidualOffDiagonal (Matrix.diagonal z*A)).submatrix r c =
      Matrix.diagonal u*M*Matrix.diagonal v := by
    rw [crossoverResidualOffDiagonal_diagonal_mul]
    ext i j
    simp only [u, v, M, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    norm_mul, norm_mul, norm_prod, norm_prod]
  change (∏ i, ‖u i‖)*‖M.det‖*(∏ i, ‖v i‖) ≤ _
  by_cases hM : M.det=0
  · simp only [hM, norm_zero, mul_zero, zero_mul]
    positivity
  let P (i : α) : Prop := (r i).isLeft
  let Q (i : α) : Prop := (c i).isRight
  have hL (i j : α) (hi : P i) (hj : ¬Q j) : M i j=0 := by
    cases hr : r i <;> cases hc : c j <;> simp_all [M, P, Q, ginibreResidualOffDiagonal]
  have hR (i j : α) (hi : ¬P i) (hj : Q j) : M i j=0 := by
    cases hr : r i <;> cases hc : c j <;> simp_all [M, P, Q, ginibreResidualOffDiagonal]
  obtain ⟨_, ⟨e⟩, _⟩ := norm_det_eq_mul_of_offDiagonal M P Q hL hR hM
  have hCount : Fintype.card {i // P i} + Fintype.card {i // ¬Q i}=Fintype.card α := by
    rw [← Fintype.card_congr e]
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  have hu₀ (i : K₀⊕K₀) : ‖Sum.elim z (fun _ ↦ (1:ℂ)) i‖ ≤
      if i.isLeft then K else 1 := by
    cases i <;> simp [hz]
  have hv₀ (i : K₀⊕K₀) : ‖Sum.elim (star ∘ z) (fun _ ↦ (1:ℂ)) i‖ ≤
      if ¬i.isRight then K else 1 := by
    cases i <;> simp [hz]
  have hu : (∏ i, ‖u i‖) ≤ K^(Fintype.card {i // P i}) :=
    prod_crossoverSpatialGauge_le P u (fun i ↦ hu₀ (r i))
  have hv : (∏ i, ‖v i‖) ≤ K^(Fintype.card {i // ¬Q i}) :=
    prod_crossoverSpatialGauge_le (fun i ↦ ¬Q i) v (fun i ↦ hv₀ (c i))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) hv
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_right_comm, ← pow_add, hCount]

theorem norm_det_submatrix_crossoverRankOneSpatialGaugedCutStaircase_le {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin l→ℝ) (y : J→ℝ) (z : J→ℂ) (r c : α→I)
    {K : ℝ} (hK : 0≤K) (hz : ∀ i, ‖z i‖≤K) :
    ‖((crossoverRankOneSpatialGaugedCutStaircase x y z).submatrix r c).det‖≤
      K^(Fintype.card α)*Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card α) x) := by
  unfold crossoverRankOneSpatialGaugedCutStaircase
  rw [norm_det_submatrix_diagonal_unit_gauge]
  · unfold crossoverRankOneSpatialCutStaircase
    refine (norm_det_submatrix_crossoverResidualOffDiagonal_diagonal_mul_le z _ r c hK hz).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK _))
    simpa only [norm_one, one_pow, one_mul] using
      norm_det_submatrix_offDiagonal_crossoverRankOneCutStaircase_le x 1 r c
  · rintro (i|i) <;> simp [norm_crossoverRankOneAngularScalar]
  · rintro (i|i) <;> simp [norm_crossoverRankOneAngularScalar]

theorem norm_coeff_crossoverRankOneCanonicalSpatialSourcePolynomial_le {p : ℕ}
    (x : Fin l→ℝ) (y : J→ℝ) (z : J→ℂ) (D : Matrix I I ℂ) (hD : IsUnit D.det)
    {K C R : ℝ} (hK : 0<K) (hC : 0≤C) (hR : 0≤R) (hz : ∀ i, ‖z i‖≤R)
    (hInv : ‖D⁻¹‖≤K) (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤C)
    (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let t := (2*K)⁻¹
    let M₁ := ginibreScalarDiagonalIntervalSupport 1 x
    let F := 1+16*C*t*Real.exp M₁
    ‖(crossoverRankOneCanonicalSourcePolynomial b y D
      (crossoverRankOneSpatialGaugedCutStaircase x y z)).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp (ginibreScalarDiagonalIntervalSupport p x))*
        (((4*C)*((l+1:ℕ):ℝ)*R)^p/(p.factorial:ℝ))/t^2 :=
  norm_coeff_crossoverRankOneCanonicalSourcePolynomial_le_of_minor_bound x y
    (crossoverRankOneSpatialGaugedCutStaircase x y z) D hD hR
    (fun r c ↦ by simpa only [Fintype.card_fin] using
      norm_det_submatrix_crossoverRankOneSpatialGaugedCutStaircase_le x y z r c hR hz)
    hK hC hInv hRow hCol

end NHBandPoisson
