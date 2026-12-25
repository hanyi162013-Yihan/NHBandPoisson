module

public import NHBandPoisson.CrossoverRankOneSchurOrdinary
public import NHBandPoisson.GinibreRankOneUnitaryCircle

/-! Multiplying all rank-one dual phases by a common phase
preserves the special and ordinary Schur determinants. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem det_crossover_fromBlocks_opposite_scalar {I K : Type*}
    [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I I ℂ) (B : Matrix I K ℂ) (C : Matrix K I ℂ) (D : Matrix K K ℂ)
    {c : ℂ} (hc : c≠0) :
    (Matrix.fromBlocks A (c • B) (c⁻¹ • C) D).det=(Matrix.fromBlocks A B C D).det := by
  let L := Matrix.fromBlocks (c • (1:Matrix I I ℂ)) (0:Matrix I K ℂ) (0:Matrix K I ℂ) 1
  let R := Matrix.fromBlocks (c⁻¹ • (1:Matrix I I ℂ)) (0:Matrix I K ℂ) (0:Matrix K I ℂ) 1
  have hLR : L*R=1 := by
    unfold L R
    simp only [Matrix.fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,smul_smul,
      inv_mul_cancel₀ hc,one_smul,smul_zero,Matrix.fromBlocks_one]
  have hD : L*(Matrix.fromBlocks A B C D)*R=Matrix.fromBlocks A (c • B) (c⁻¹ • C) D := by
    unfold L R
    simp only [Matrix.fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,smul_smul,
      inv_mul_cancel₀ hc,one_smul]
  have h := congrArg Matrix.det hLR
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [← hD,Matrix.det_mul,Matrix.det_mul,mul_right_comm,h,one_mul]

set_option maxHeartbeats 1500000 in
theorem ginibreFormalFactoredDeterminant_opposite_scalar {L k p : ℕ}
    (D : Matrix (Fin p) (Fin p) ℂ) (z : Fin k → ℂ)
    (E B : Fin L → Matrix (Fin p) (Fin p) ℂ) (w : Fin L → Fin L → ℂ)
    (n : ℕ) (x y : Fin L → Matrix (Fin k) (Fin k) ℂ) {c : ℂ} (hc : c≠0) :
    ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n (fun i ↦ c • x i) (fun i ↦ c⁻¹ • y i) =
      ginibreFormalFactoredDeterminant (RingHom.id ℂ) D z E B w n x y := by
  have hSp : (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B
      (fun i ↦ c • x i) (fun i ↦ c⁻¹ • y i)).det =
      (ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y).det := by
    unfold ginibreFormalSpecialMatrix
    refine Eq.trans (congrArg Matrix.det ?_) (det_crossover_fromBlocks_opposite_scalar _ _ _ _ hc)
    ext (i|i) (j|j)
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ c,← Finset.mul_sum,mul_neg]
    · simp only [Matrix.fromBlocks_apply₂₁,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ c⁻¹,← Finset.mul_sum]
    · rfl
  have hOrd (i : Fin L) :
      (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ w j i) i
        (fun j ↦ c • x j) (fun j ↦ c⁻¹ • y j)).det =
      (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) z (fun j ↦ w j i) i x y).det := by
    unfold ginibreFormalOrdinaryMatrix
    refine Eq.trans (congrArg Matrix.det ?_) (det_crossover_fromBlocks_opposite_scalar _ _ _ _ hc)
    ext (j|j) (k|k)
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,mul_neg]
    · simp only [Matrix.fromBlocks_apply₂₁,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ c⁻¹,← Finset.mul_sum]
    · rfl
  simp only [ginibreFormalFactoredDeterminant,hSp,hOrd]

local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibreRingRedistributedIntegrand_rankOne_phaseInvariant {l : ℕ}
    (z : F → ℂ) (A : M) (Q : Matrix (Fin (l+1)×F) F ℂ)
    (P : Matrix (Fin (l+1)×F) (Fin (1*l)) ℂ)
    (X : Fin (l+1) → M) (Y : Fin (l+1) → U) (n : ℕ) (u : U) :
    ginibreRingRedistributedIntegrand z A Q P X (fun i ↦ u*Y i) n =
      ginibreRingRedistributedIntegrand z A Q P X Y n := by
  let c := u.val 0 0
  have hu : u.val=c • (1:M) := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,c]
  have hc₀ : ‖c‖=1 := norm_ginibreRankOneUnitary_entry u
  have hc : c≠0 := by intro h; rw [h,norm_zero] at hc₀; norm_num at hc₀
  have hStar : star c=c⁻¹ := by
    apply (mul_right_inj' hc).mp
    have h : c*star c=1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc₀,one_pow,Complex.ofReal_one]
    rw [h,mul_inv_cancel₀ hc]
  have hUpper (i : Fin (l+1)) : X i*((u*Y i).val)=c • (X i*(Y i).val) := by
    change X i*(u.val*(Y i).val)=_
    rw [hu,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have hLower (i : Fin (l+1)) : ((u*Y i).val)ᴴ=c⁻¹ • (Y i).valᴴ := by
    change (u.val*(Y i).val)ᴴ=_
    rw [hu,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.mul_smul,Matrix.mul_one,hStar]
  simp only [ginibreRingRedistributedIntegrand,hUpper,hLower,
    ginibreFormalFactoredDeterminant_opposite_scalar _ _ _ _ _ _ _ _ hc]

end NHBandPoisson
