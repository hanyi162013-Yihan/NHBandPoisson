module

public import NHBandPoisson.GinibreWeightedCovarianceTrace
public import NHBandPoisson.GinibrePolarDeterminantPolynomial
public import NHBandPoisson.SchurFlagDeterminantBounds

/-! The special determinant envelope from the mean energy and the compressed covariance bounds. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "T" => Fin m
local notation "M" => Matrix T T ℂ
local notation "Y" => J → Matrix F F ℂ

private def entryNormSqSum {I I' : Type*} [Fintype I] [Fintype I'] (A : Matrix I I' ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

private theorem entryNormSqSum_eq_trace {I I' : Type*} [Fintype I] [Fintype I']
    (A : Matrix I I' ℂ) :
    entryNormSqSum A = (Aᴴ*A).trace.re :=
  (trace_re_conjTranspose_mul_eq_sum_directionLengthSq A).symm

private theorem entryNormSqSum_fromBlocks {I J₀ : Type*} [Fintype I] [Fintype J₀]
    (A : Matrix I I ℂ) (B : Matrix I J₀ ℂ) (C : Matrix J₀ I ℂ) (D : Matrix J₀ J₀ ℂ) :
    entryNormSqSum (Matrix.fromBlocks A B C D) =
      entryNormSqSum A + entryNormSqSum B + entryNormSqSum C + entryNormSqSum D := by
  simp only [entryNormSqSum,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Finset.sum_add_distrib]
  ring

private theorem entryNormSqSum_blockDiagonal (A : F → M) :
    entryNormSqSum (Matrix.blockDiagonal A) = ∑ a, entryNormSqSum (A a) := by
  simp only [entryNormSqSum,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    apply_ite (fun z : ℂ ↦ ‖z‖^2),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact Finset.sum_comm

private theorem entryNormSqSum_scalarOne (z : ℂ) :
    entryNormSqSum (z • (1:M)) = (m:ℝ)*‖z‖^2 := by
  simp only [entryNormSqSum,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_zero,
    mul_one,apply_ite (fun z : ℂ ↦ ‖z‖^2),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem entryNormSqSum_sub_le (A B : M) :
    entryNormSqSum (A-B) ≤ 2*(entryNormSqSum A + entryNormSqSum B) := by
  unfold entryNormSqSum
  simp only [Finset.mul_sum,← Finset.sum_add_distrib, mul_add]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h := norm_sub_le (A i j) (B i j)
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [Matrix.sub_apply]
  nlinarith only [hp,sq_nonneg (‖A i j‖-‖B i j‖)]

private theorem entryNormSqSum_flavorDiagonal_le (D : M) (z : F → ℂ) {α e : ℝ}
    (hD : entryNormSqSum D ≤ α) (hz : ∀ a, ‖z a‖ ≤ e) :
    entryNormSqSum (Matrix.blockDiagonal (fun a ↦ z a • (1:M)-D)) ≤
      (k:ℝ)*(2*((m:ℝ)*e^2+α)) := by
  rw [entryNormSqSum_blockDiagonal]
  calc
    _ ≤ ∑ _ : F, 2*((m:ℝ)*e^2+α) := by
      apply Finset.sum_le_sum
      intro a _
      have h := entryNormSqSum_sub_le (z a • (1:M)) D
      rw [entryNormSqSum_scalarOne] at h
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hD) (by norm_num))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz a) _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

private theorem entryNormSqSum_flavorWeighted_le (E : J → M) (x : Y) {b : ℝ}
    (hE : ∀ i, (E i).PosSemidef) (hSum : ((1:M)-∑ i, E i).PosSemidef)
    (hb : 0 ≤ b) (hx : ∀ i a a', ‖x i a a'‖ ≤ b) :
    entryNormSqSum (Matrix.of (fun p q : T × F ↦ ∑ i : J, E i p.1 q.1 * x i p.2 q.2)) ≤
      (k:ℝ)^2*((m:ℝ)*b^2) := by
  let S (a a' : F) : M := ∑ i : J, x i a a' • E i
  have h (a a' : F) : entryNormSqSum (S a a') ≤ (m:ℝ)*b^2 := by
    rw [entryNormSqSum_eq_trace]
    simpa only [Fintype.card_fin] using
      trace_re_weightedCovariance_adjoint_mul_le E hE hSum (fun i ↦ x i a a') b hb (fun i ↦ hx i a a')
  have hEntry (p q : T × F) :
      (∑ i : J, E i p.1 q.1 * x i p.2 q.2) = S p.2 q.2 p.1 q.1 := by
    simp only [S,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  calc
    _ = ∑ a : F, ∑ a' : F, ∑ i : T, ∑ j : T, ‖S a a' i j‖^2 := by
      simp only [entryNormSqSum,Matrix.of_apply,hEntry,Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have hh (i : T) : (∑ j : T, ∑ a' : F, ‖S a a' i j‖^2) =
          ∑ a' : F, ∑ j : T, ‖S a a' i j‖^2 := Finset.sum_comm
      simp_rw [hh]
      exact Finset.sum_comm
    _ ≤ ∑ _a : F, ∑ _a' : F, (m:ℝ)*b^2 := by
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦ h a a'
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

set_option maxHeartbeats 3900000 in
theorem trace_re_ginibreFormalSpecialMatrix_adjoint_mul_le
    (D : M) (z : F → ℂ) (E B : J → M) (x y : Y)
    {α e b : ℝ} (hb : 0 ≤ b)
    (hD : (Dᴴ*D).trace.re ≤ α) (hz : ∀ a, ‖z a‖ ≤ e)
    (hE : ∀ i, (E i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hSumE : ((1:M)-∑ i, E i).PosSemidef) (hSumB : ((1:M)-∑ i, B i).PosSemidef)
    (hx : ∀ i a a', ‖x i a a'‖ ≤ b) (hy : ∀ i a a', ‖y i a a'‖ ≤ b) :
    let H := ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y
    (Hᴴ*H).trace.re ≤ (2*(m*k):ℕ)*(1+2*e^2+(k:ℝ)*b^2)+4*(k:ℝ)*α := by
  intro H
  have hD' : entryNormSqSum D ≤ α := by rwa [entryNormSqSum_eq_trace]
  have hDiag := entryNormSqSum_flavorDiagonal_le D z hD' hz
  have hUpper := entryNormSqSum_flavorWeighted_le E x hE hSumE hb hx
  have hLower := entryNormSqSum_flavorWeighted_le B y hB hSumB hb hy
  have hAdj (C : Matrix (T × F) (T × F) ℂ) : entryNormSqSum Cᴴ = entryNormSqSum C := by
    unfold entryNormSqSum
    simp only [Matrix.conjTranspose_apply,norm_star]
    exact Finset.sum_comm
  rw [← entryNormSqSum_eq_trace]
  unfold H ginibreFormalSpecialMatrix
  have hMap (C : Matrix (T × F) (T × F) ℂ) : C.map (RingHom.id ℂ) = C := rfl
  have hBottom :
      entryNormSqSum (Matrix.blockDiagonal (fun a ↦ (z a • (1:M)-D)ᴴ)) =
        entryNormSqSum (Matrix.blockDiagonal (fun a ↦ z a • (1:M)-D)) := by
    rw [← Matrix.blockDiagonal_conjTranspose,hAdj]
  simp only [RingHom.id_apply,hMap,entryNormSqSum_fromBlocks,hBottom]
  have hSign :
      entryNormSqSum (Matrix.of (fun p q : T × F ↦ -∑ i : J, E i p.1 q.1*x i p.2 q.2)) =
        entryNormSqSum (Matrix.of (fun p q : T × F ↦ ∑ i : J, E i p.1 q.1*x i p.2 q.2)) := by
    simp only [entryNormSqSum,Matrix.of_apply,norm_neg]
  rw [hSign]
  push_cast
  have hm' : 0 ≤ (m:ℝ)*(k:ℝ) := by positivity
  nlinarith only [hDiag,hUpper,hLower,hm']

/-- The special factor has a power envelope of order its dimension times an exponential
in the Hilbert–Schmidt energy of the complementary mean. -/
theorem norm_det_sq_ginibreFormalSpecialMatrix_le
    (hk : 0 < k) (hm : 0 < m) (D : M) (z : F → ℂ) (E B : J → M) (x y : Y)
    {α e b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hD : (Dᴴ*D).trace.re ≤ α) (hz : ∀ a, ‖z a‖ ≤ e)
    (hE : ∀ i, (E i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hSumE : ((1:M)-∑ i, E i).PosSemidef) (hSumB : ((1:M)-∑ i, B i).PosSemidef)
    (hx : ∀ i a a', ‖x i a a'‖ ≤ b) (hy : ∀ i a a', ‖y i a a'‖ ≤ b) :
    ‖(ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y).det‖^2 ≤
      (1+2*e^2+(k:ℝ)*b^2)^(2*(m*k)) * Real.exp (4*(k:ℝ)*α) := by
  let H := ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y
  have hN : Fintype.card (GinibreDualityFlavorIndex m k) = 2*(m*k) := by
    simp [GinibreDualityFlavorIndex,GinibreFlavorIndex]
    omega
  have hCard : 0 < Fintype.card (GinibreDualityFlavorIndex m k) := by rw [hN]; positivity
  have h := trace_re_ginibreFormalSpecialMatrix_adjoint_mul_le D z E B x y hb hD hz hE hB hSumE hSumB hx hy
  rw [← hN] at h
  have hBase : 1 ≤ 1+2*e^2+(k:ℝ)*b^2 := by
    have h₁ : 0 ≤ 2*e^2 := by positivity
    have h₂ : 0 ≤ (k:ℝ)*b^2 := by positivity
    linarith
  have hBound := norm_det_sq_le_exponential_of_gramTrace H hCard hBase
    (show 0 ≤ 4*(k:ℝ)*α by positivity) h
  rwa [hN] at hBound

end NHBandPoisson
