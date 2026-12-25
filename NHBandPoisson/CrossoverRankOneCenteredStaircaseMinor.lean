module

public import NHBandPoisson.CrossoverRankOneSpatialStaircaseMinor
public import NHBandPoisson.RankOneDetAdjugate

/-! Subtracting the normal projection from the causal staircase costs
only one row replacement in each square minor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneCutScale (x : Fin l→ℝ) (i : J) : ℂ :=
  (Real.exp (crossoverCutHeight x i/2):ℂ)

def crossoverRankOneCenteredCutStaircase (x : Fin l→ℝ) (μ : J→ℝ) : Matrix J J ℂ :=
  let A := crossoverRankOneCutStaircase x 1
  let H := crossoverRankOneCutScale x
  A-Matrix.vecMulVec H (fun j ↦ ∑ s : J, (μ s:ℂ)*(H s)⁻¹*A s j)

private theorem norm_crossoverRankOneCutScale_div_le (x : Fin l→ℝ) (i j : J) :
    ‖crossoverRankOneCutScale x i*(crossoverRankOneCutScale x j)⁻¹‖≤
      Real.exp (ginibreScalarDiagonalIntervalSupport 1 x/2) := by
  unfold crossoverRankOneCutScale
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h := abs_crossoverCutHeight_sub_le x i j
  linarith only [(le_abs_self (crossoverCutHeight x i-crossoverCutHeight x j)).trans h]

private theorem det_sub_vecMulVec_eq_updateRow_sum {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (u v : α→ℂ) :
    (A-Matrix.vecMulVec u v).det=A.det - ∑ i, u i*(A.updateRow i v).det := by
  have h : A-Matrix.vecMulVec u v=A+Matrix.vecMulVec (-u) v := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.neg_apply, neg_mul,
      sub_eq_add_neg]
  rw [h, det_add_vecMulVec_eq_adjugate, Matrix.dotProduct_mulVec]
  have hRow (i : α) : (A.updateRow i v).det=(v ᵥ* A.adjugate) i := by
    rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose, Matrix.mulVec_transpose]
  simp only [hRow, dotProduct, Pi.neg_apply, mul_comm (a:=(v ᵥ* A.adjugate) _), neg_mul,
    ← Finset.sum_neg_distrib, sub_eq_add_neg]

set_option maxHeartbeats 1600000 in
theorem norm_det_submatrix_crossoverRankOneCenteredCutStaircase_le_of_le {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin l→ℝ) (μ : J→ℝ)
    (hμ : ∀ s, 0≤μ s) (hM : (∑ s, μ s)=1) {p : ℕ} (hp : Fintype.card α≤p) (r c : α→J) :
    ‖((crossoverRankOneCenteredCutStaircase x μ).submatrix r c).det‖≤
      (1+(Fintype.card α:ℝ)*Real.exp (ginibreScalarDiagonalIntervalSupport 1 x/2))*
        Real.exp (ginibreScalarDiagonalIntervalSupport p x/2) := by
  let H := crossoverRankOneCutScale x
  let A := crossoverRankOneCutStaircase x 1
  let B := A.submatrix r c
  let v (j : α) := ∑ s : J, (μ s:ℂ)*(H s)⁻¹*A s (c j)
  let F := Real.exp (ginibreScalarDiagonalIntervalSupport p x/2)
  let G := Real.exp (ginibreScalarDiagonalIntervalSupport 1 x/2)
  have hMat : (crossoverRankOneCenteredCutStaircase x μ).submatrix r c =
      B-Matrix.vecMulVec (H ∘ r) v := rfl
  have hBase (r' : α→J) : ‖(A.submatrix r' c).det‖≤F := by
    simpa only [A, F, norm_one, one_pow, one_mul, div_eq_mul_inv, mul_comm (ginibreScalarDiagonalIntervalSupport _ x)]
      using norm_det_submatrix_crossoverRankOneCutStaircase_le hp x 1 r' c
  have hRow (i : α) :
      (B.updateRow i v).det =
        ∑ s : J, ((μ s:ℂ)*(H s)⁻¹)*(A.submatrix (Function.update r i s) c).det := by
    let L : (α→ℂ)→ₗ[ℂ]ℂ :=
      ⟨⟨fun w ↦ (B.updateRow i w).det, Matrix.det_updateRow_add B i⟩,
        Matrix.det_updateRow_smul B i⟩
    have hV : v=∑ s : J, ((μ s:ℂ)*(H s)⁻¹) • (fun j : α ↦ A s (c j)) := by
      funext j
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change L v=_
    rw [hV, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul, smul_eq_mul]
    change ((μ s:ℂ)*(H s)⁻¹)*(B.updateRow i (fun j ↦ A s (c j))).det = _
    have hE : B.updateRow i (fun j ↦ A s (c j))=A.submatrix (Function.update r i s) c := by
      ext j k
      by_cases h : j=i <;> simp [h, B, Matrix.updateRow_apply]
    rw [hE]
  have hTerm (i : α) : ‖H (r i)*(B.updateRow i v).det‖≤G*F := by
    rw [hRow, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ s : J, μ s*(G*F) := by
        apply Finset.sum_le_sum
        intro s _
        have hFactor :
            H (r i)*(((μ s:ℂ)*(H s)⁻¹)*(A.submatrix (Function.update r i s) c).det) =
              (μ s:ℂ)*(H (r i)*(H s)⁻¹)*(A.submatrix (Function.update r i s) c).det := by ring
        rw [hFactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ s), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_crossoverRankOneCutScale_div_le x (r i) s)
            (hBase (Function.update r i s)) (norm_nonneg _) (Real.exp_nonneg _)) (hμ s)
      _ = _ := by rw [← Finset.sum_mul, hM, one_mul]
  rw [hMat, det_sub_vecMulVec_eq_updateRow_sum]
  change ‖B.det-(∑ i, H (r i)*(B.updateRow i v).det)‖≤(1+(Fintype.card α:ℝ)*G)*F
  have hSum : ‖∑ i, H (r i)*(B.updateRow i v).det‖≤(Fintype.card α:ℝ)*(G*F) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ ↦ hTerm i)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (hBase r) hSum).trans_eq (by ring))

theorem norm_det_submatrix_crossoverRankOneCenteredCutStaircase_le {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin l→ℝ) (μ : J→ℝ)
    (hμ : ∀ s, 0≤μ s) (hM : (∑ s, μ s)=1) (r c : α→J) :
    ‖((crossoverRankOneCenteredCutStaircase x μ).submatrix r c).det‖≤
      (1+(Fintype.card α:ℝ)*Real.exp (ginibreScalarDiagonalIntervalSupport 1 x/2))*
        Real.exp (ginibreScalarDiagonalIntervalSupport (Fintype.card α) x/2) :=
  norm_det_submatrix_crossoverRankOneCenteredCutStaircase_le_of_le x μ hμ hM le_rfl r c

theorem norm_det_submatrix_crossoverRankOneCenteredSpatialOffDiagonal_le {α : Type*}
    [Fintype α] [DecidableEq α] (x : Fin l→ℝ) (μ : J→ℝ)
    (hμ : ∀ s, 0≤μ s) (hM : (∑ s, μ s)=1) (z : J→ℂ)
    {R : ℝ} (hR : 0≤R) (hz : ∀ i, ‖z i‖≤R) (r c : α→J⊕J) :
    let p := Fintype.card α
    let G := Real.exp (ginibreScalarDiagonalIntervalSupport 1 x/2)
    ‖((ginibreResidualOffDiagonal (Matrix.diagonal z*crossoverRankOneCenteredCutStaircase x μ)).submatrix
      r c).det‖≤R^p*(1+(p:ℝ)*G)^2*Real.exp (ginibreScalarDiagonalIntervalSupport p x) := by
  intro p G
  let A := crossoverRankOneCenteredCutStaircase x μ
  let D := (1+(p:ℝ)*G)*Real.exp (ginibreScalarDiagonalIntervalSupport p x/2)
  have hD : 0≤D := by unfold D G; positivity
  have hA := norm_det_submatrix_ginibreResidualOffDiagonal_le_of_minors A r c
    (R:=1) zero_le_one hD (fun β _ _ hCard r' c' ↦ by
      simp only [one_pow, one_mul]
      refine (norm_det_submatrix_crossoverRankOneCenteredCutStaircase_le_of_le
        x μ hμ hM hCard r' c').trans ?_
      have hp : (Fintype.card β:ℝ)≤p := by exact_mod_cast hCard
      unfold D
      gcongr)
  simp only [one_pow, one_mul] at hA
  calc
    _ ≤ R^p*‖((ginibreResidualOffDiagonal A).submatrix r c).det‖ :=
      norm_det_submatrix_crossoverResidualOffDiagonal_diagonal_mul_le z A r c hR hz
    _ ≤ R^p*D^2 := mul_le_mul_of_nonneg_left hA (pow_nonneg hR _)
    _ = _ := by
      unfold D
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, ← mul_assoc]
      rw [show ginibreScalarDiagonalIntervalSupport p x/2 + ginibreScalarDiagonalIntervalSupport p x/2 =
        ginibreScalarDiagonalIntervalSupport p x by ring]

end NHBandPoisson
