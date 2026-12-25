module

public import NHBandPoisson.GinibreFrameTriangularChart
public import NHBandPoisson.GinibreL2InversePerturbation

/-! Uniform quadratic remainders for triangular increments and both relative Gram matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem l2_norm_diagonal_le (d : I → ℂ) {s : ℝ}
    (hs : 0≤s) (h : ∀ i, ‖d i‖≤s) : ‖Matrix.diagonal d‖≤s := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hs).mpr h

theorem ginibreFrameTriangular_taylor (x : X) {s : ℝ}
    (hs : 0≤s) (hs' : s≤1/4)
    (hN : ‖ginibreFrameShear x‖≤s) (ha : ∀ i, |x.1 i/2|≤s) :
    ‖ginibreFrameLinearPart x‖≤2*s ∧
      ‖ginibreFrameTriangular x-1-ginibreFrameLinearPart x‖≤6*s^2 ∧
      ‖ginibreFrameTriangular x-1‖≤4*s := by
  let N := ginibreFrameShear x
  let a (i : I) := x.1 i/2
  let D := ginibreFrameDiagonal x
  let E : M := Matrix.diagonal (fun i ↦ Complex.ofReal (a i))
  let B := (1:M)-N
  let g := ginibreFrameTriangular x
  let H := ginibreFrameLinearPart x
  let R := D-1-E
  have hG : B*g=D := one_sub_ginibreFrameShear_mul_triangular x
  have hH : H=N+E := rfl
  have hBd : IsUnit B.det := by change IsUnit (((1:M)-ginibreFrameShear x).det); simp [det_one_sub_ginibreFrameShear]
  have hBi : ‖B⁻¹‖≤2 := by
    have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
    have h : ‖(1:M)⁻¹‖*‖B-1‖≤1/2 := by
      rw [hOne,norm_one,one_mul,show B-1 = -N by unfold B; abel,norm_neg]
      exact hN.trans (hs'.trans (by norm_num))
    simpa only [hOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using
      (isUnit_det_ginibrePerturbed_and_inverse_le _ B (by simp)
        (by norm_num : (1/2:ℝ)<1) h).2
  have hE : ‖E‖≤s := l2_norm_diagonal_le _ hs fun i ↦ by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha i
  have hR : ‖R‖≤s^2 := by
    have he : R=Matrix.diagonal (fun i ↦ Complex.ofReal (Real.exp (a i)-1-a i)) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [R,D,E,ginibreFrameDiagonal,a,Complex.ofReal_sub]
      · simp [R,D,E,ginibreFrameDiagonal,a,hij]
    rw [he]
    apply l2_norm_diagonal_le _ (sq_nonneg s)
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Real.abs_exp_sub_one_sub_id_le ((ha i).trans (hs'.trans (by norm_num)))).trans
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2)
  have hEq : g-1-H=B⁻¹*(R+N*N+N*E) := by
    have he : B*(g-1-H)=R+N*N+N*E := by
      rw [Matrix.mul_sub,Matrix.mul_sub,hG,Matrix.mul_one,hH]
      unfold B R
      noncomm_ring
    have ht := congrArg (fun A : M ↦ B⁻¹*A) he
    rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul B hBd,Matrix.one_mul] at ht
  have hNormH : ‖H‖≤2*s := by
    rw [hH]
    exact (norm_add_le _ _).trans ((add_le_add hN hE).trans_eq (by ring))
  have hNN : ‖N*N‖≤s^2 := (norm_mul_le _ _).trans (by rw [pow_two]; gcongr)
  have hNE : ‖N*E‖≤s^2 := (norm_mul_le _ _).trans (by rw [pow_two]; gcongr)
  have hErr : ‖g-1-H‖≤6*s^2 := by
    rw [hEq]
    have hSum : ‖R+N*N+N*E‖≤3*s^2 :=
      (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hR hNN)) hNE).trans_eq (by ring))
    calc
      _ ≤ ‖B⁻¹‖*‖R+N*N+N*E‖ := norm_mul_le _ _
      _ ≤ (2:ℝ)*(3*s^2) := mul_le_mul hBi hSum (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  refine ⟨hNormH,hErr,?_⟩
  change ‖g-1‖≤4*s
  rw [show g-1=(g-1-H)+H by abel]
  refine (norm_add_le _ _).trans ((add_le_add hErr hNormH).trans ?_)
  nlinarith [mul_nonneg hs (show 0≤(1/4:ℝ)-s by linarith)]

theorem ginibreFrameTriangular_gram_taylor (x : X) {s : ℝ}
    (hs : 0≤s) (hs' : s≤1/4)
    (hN : ‖ginibreFrameShear x‖≤s) (ha : ∀ i, |x.1 i/2|≤s) :
    let g := ginibreFrameTriangular x
    let Y := hermitianMatrixOfCoordinates x
    ‖g*gᴴ-1-Y‖≤28*s^2 ∧ ‖gᴴ*g-1-Y‖≤28*s^2 := by
  let g := ginibreFrameTriangular x
  let H := ginibreFrameLinearPart x
  let Y := hermitianMatrixOfCoordinates x
  let E := g-1
  let R := E-H
  obtain ⟨_,hR,hE⟩ := ginibreFrameTriangular_taylor x hs hs' hN ha
  change ‖R‖≤6*s^2 at hR
  change ‖E‖≤4*s at hE
  have hY : H+Hᴴ=Y := ginibreFrameLinearPart_add_conjTranspose x
  have hL : g*gᴴ-1-Y=R+Rᴴ+E*Eᴴ := by
    rw [← hY]
    simp only [R,E,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    noncomm_ring
  have hR' : gᴴ*g-1-Y=R+Rᴴ+Eᴴ*E := by
    rw [← hY]
    simp only [R,E,Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
    noncomm_ring
  have hA : ‖E*Eᴴ‖≤16*s^2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul hE hE (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB : ‖Eᴴ*E‖≤16*s^2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul hE hE (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hb (T : M) (hT : ‖T‖≤16*s^2) : ‖R+Rᴴ+T‖≤28*s^2 := by
    have hSum : ‖R+Rᴴ‖≤6*s^2+6*s^2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact add_le_add hR hR
    exact (norm_add_le _ _).trans ((add_le_add hSum hT).trans_eq (by ring))
  change ‖g*gᴴ-1-Y‖≤28*s^2 ∧ ‖gᴴ*g-1-Y‖≤28*s^2
  rw [hL,hR']
  exact ⟨hb _ hA,hb _ hB⟩

end NHBandPoisson
