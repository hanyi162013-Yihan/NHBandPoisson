module

public import NHBandPoisson.GinibreCyclicFilterDeterminant
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The scalar cyclic filter and its Hermitian-coordinate extension have bounded inverse operator norm. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

theorem l2_norm_inv_ginibreWeightedIsometry_le {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (U : Matrix J J ℝ) (hU : ‖U‖≤1) (β₀ β₁ : ℝ) {η : ℝ}
    (hη : η<1) (hβ : 1/2≤β₁) (hRatio : |(-β₀)/β₁|≤η)
    (hDet : IsUnit (β₁ • (1:Matrix J J ℝ)+β₀ • U).det) :
    ‖(β₁ • (1:Matrix J J ℝ)+β₀ • U)⁻¹‖≤2/(1-η) := by
  let A := β₁ • (1:Matrix J J ℝ)+β₀ • U
  let V := A⁻¹
  have hβ₀ : 0<β₁ := by linarith
  have hRatio' : |β₀|≤η*β₁ := by
    rw [abs_div,abs_neg,abs_of_pos hβ₀,div_le_iff₀ hβ₀] at hRatio
    exact hRatio
  have h := Matrix.mul_nonsing_inv A hDet
  change (β₁ • (1:Matrix J J ℝ)+β₀ • U)*V=1 at h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul] at h
  have hV : β₁ • V=1-β₀ • (U*V) := eq_sub_of_add_eq h
  have hB : β₁*‖V‖≤1+|β₀| *‖V‖ := by
    calc
      _ = ‖β₁ • V‖ := by rw [norm_smul,Real.norm_of_nonneg hβ₀.le]
      _ ≤ ‖(1:Matrix J J ℝ)‖+‖β₀ • (U*V)‖ := by rw [hV]; exact norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one,norm_smul,Real.norm_eq_abs]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          ((norm_mul_le U V).trans (mul_le_of_le_one_left (norm_nonneg _) hU)) (abs_nonneg _)) _
  have hGap : (1-η)/2≤β₁ - |β₀| := by
    calc
      _ = (1/2)*(1-η) := by ring
      _ ≤ β₁*(1-η) := mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hη.le)
      _ ≤ _ := by linarith only [show |β₀|≤β₁*η by simpa only [mul_comm] using hRatio']
  have hNorm : ((1-η)/2)*‖V‖≤1 :=
    (mul_le_mul_of_nonneg_right hGap (norm_nonneg _)).trans (by
      rw [sub_mul]
      linarith only [hB])
  change ‖V‖≤_
  apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
  linarith only [hNorm, mul_comm ‖V‖ (1-η)]

theorem isUnit_det_ginibreCyclicFilterMatrix (l : ℕ) (β₀ β₁ : ℝ) (hβ : 0<β₁)
    (hRatio : |(-β₀)/β₁|<1) :
    IsUnit (ginibreCyclicFilterMatrix (l+1) β₀ β₁).det := by
  rw [det_ginibreCyclicFilterMatrix]
  apply isUnit_iff_ne_zero.mpr
  apply (sub_pos.mpr _).ne'
  rw [abs_div,abs_of_pos hβ,div_lt_one hβ] at hRatio
  apply (le_abs_self _).trans_lt
  rw [abs_pow]
  exact pow_lt_pow_left₀ hRatio (abs_nonneg _) (Nat.succ_ne_zero l)

theorem ginibreCyclicFilterMatrix_eq_permMatrix (n : ℕ) (β₀ β₁ : ℝ) :
    ginibreCyclicFilterMatrix n β₀ β₁ =
      β₁ • 1+β₀ • (show Equiv.Perm (Fin n) from (finRotate n).symm).permMatrix ℝ := by
  ext i j
  have hRotate : (finRotate n).symm i=j ↔ i=finRotate n j := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg (finRotate n) h
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg (finRotate n).symm h
  simp only [ginibreCyclicFilterMatrix,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
    Option.mem_some_iff,hRotate,smul_eq_mul]
  simp only [mul_ite,mul_one,mul_zero]

theorem ginibrePermMatrix_kronecker_one {I K : Type*} [DecidableEq I] [DecidableEq K]
    (σ : Equiv.Perm I) :
    (σ.permMatrix ℝ) ⊗ₖ (1:Matrix K K ℝ) =
      (show Equiv.Perm (I × K) from σ.prodCongr (Equiv.refl K)).permMatrix ℝ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.kronecker_apply,Matrix.one_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply,Option.mem_some_iff,Equiv.prodCongr_apply]
  by_cases h : σ i=j <;> by_cases h' : a=b <;> simp [h,h']

theorem l2_norm_inv_ginibreCyclicFilterMatrix_real_coordinates_le (l k : ℕ) (hk : 0<k)
    (β₀ β₁ : ℝ) {η : ℝ} (hη : η<1) (hβ : 1/2≤β₁) (hRatio : |(-β₀)/β₁|≤η) :
    ‖((ginibreCyclicFilterMatrix (l+1) β₀ β₁) ⊗ₖ
      (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ))⁻¹‖≤2/(1-η) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let B := ginibreCyclicFilterMatrix (l+1) β₀ β₁
  let C := B ⊗ₖ (1:Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
  let σ : Equiv.Perm (Fin (l+1) × (Fin k × Fin k)) := (finRotate (l+1)).symm.prodCongr (Equiv.refl (Fin k × Fin k))
  have hForm : C=β₁ • 1+β₀ • σ.permMatrix ℝ := by
    dsimp only [C,B,σ]
    rw [ginibreCyclicFilterMatrix_eq_permMatrix,Matrix.add_kronecker,Matrix.smul_kronecker,
      Matrix.smul_kronecker,Matrix.one_kronecker_one,ginibrePermMatrix_kronecker_one]
  have h : IsUnit C.det := by
    dsimp only [C]
    rw [Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one]
    exact (isUnit_det_ginibreCyclicFilterMatrix l β₀ β₁ (by linarith) (hRatio.trans_lt hη)).pow _
  rw [hForm] at h
  change ‖C⁻¹‖≤_
  rw [hForm]
  exact l2_norm_inv_ginibreWeightedIsometry_le _ (Matrix.permMatrix_l2_opNorm_le σ) _ _ hη hβ hRatio h

end NHBandPoisson
