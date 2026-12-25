module

public import NHBandPoisson.QuadraticRingPrefixCovariance
public import NHBandPoisson.RingFlatScoreBounds
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The circulant flat precision admits a first-order cyclic factor
with inverse bounded in the sum-of-absolute-values norm. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem exists_flatScore_cyclicFactor_parameters {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) :
    ∃ κ ρ : ℝ, 1/9 ≤ κ ∧ |ρ| ≤ 1-δ/2 ∧
      κ*(1+ρ^2) = (4-2*q)/9 ∧ κ*ρ = (2*q-1)/9 := by
  let d := (4-2*q)/9
  let b := (2*q-1)/9
  have hd : 2/9 ≤ d := by unfold d; linarith
  have hd' : d ≤ 4/9 := by unfold d; linarith
  have hGap : 2*δ/9 ≤ d-2*|b| := flatScoreLinear_diagonalDominance hq hδ.le hδ' hBulk
  have hDisc : 0 ≤ d^2-4*b^2 := by
    have h := mul_nonneg (show 0 ≤ d-2*|b| by linarith)
      (show 0 ≤ d+2*|b| by linarith [abs_nonneg b])
    nlinarith only [h,sq_abs b]
  let s := Real.sqrt (d^2-4*b^2)
  let κ := (d+s)/2
  let ρ := b/κ
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = d^2-4*b^2 := Real.sq_sqrt hDisc
  have hκ : 1/9 ≤ κ := by unfold κ; linarith
  have hκp : 0 < κ := (by norm_num : (0:ℝ) < 1/9).trans_le hκ
  have hρ : |ρ| ≤ 1-δ/2 := by
    have hR : 0 ≤ 1-δ/2 := by linarith
    have hD : d/2 ≤ κ := by unfold κ; linarith
    have h := mul_le_mul_of_nonneg_left hD hR
    have h' := mul_le_mul_of_nonneg_left hd' hδ.le
    unfold ρ
    rw [abs_div,abs_of_pos hκp]
    apply (div_le_iff₀ hκp).mpr
    nlinarith only [h,h',hGap]
  refine ⟨κ,ρ,hκ,hρ,?_,?_⟩
  · have hK : κ^2-d*κ+b^2 = 0 := by unfold κ; nlinarith only [hs₂]
    change κ*(1+(b/κ)^2) = d
    field_simp [hκp.ne']
    nlinarith only [hK]
  · change κ*(b/κ) = b
    field_simp [hκp.ne']

def cyclicInnovationMatrix (ρ : ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  1-ρ • Equiv.Perm.permMatrix ℝ (finRotate ℓ).symm

theorem cyclicInnovationMatrix_mulVec (ρ : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) (i : Fin ℓ) :
    (cyclicInnovationMatrix ρ ℓ *ᵥ v) i = v i-ρ*v ((finRotate ℓ).symm i) := by
  rw [cyclicInnovationMatrix,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.permMatrix_mulVec]
  rfl

theorem cyclicInnovationMatrix_conjTranspose_mulVec (ρ : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) (i : Fin ℓ) :
    ((cyclicInnovationMatrix ρ ℓ)ᴴ *ᵥ v) i = v i-ρ*v (finRotate ℓ i) := by
  simp only [cyclicInnovationMatrix,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_permMatrix,
    Equiv.Perm.inv_def,Equiv.symm_symm,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.permMatrix_mulVec]
  rfl

theorem flatScorePrecision_eq_cyclicFactor {q κ ρ : ℝ}
    (hκ : κ*(1+ρ^2) = (4-2*q)/9) (hρ : κ*ρ = (2*q-1)/9) (ℓ : ℕ) :
    flatScorePrecision q ℓ = κ • ((cyclicInnovationMatrix ρ ℓ)ᴴ*cyclicInnovationMatrix ρ ℓ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext i
  rw [flatScorePrecision_mulVec,flatScoreLinear_apply,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    Pi.smul_apply,smul_eq_mul,cyclicInnovationMatrix_conjTranspose_mulVec,
    cyclicInnovationMatrix_mulVec,cyclicInnovationMatrix_mulVec,Equiv.symm_apply_apply]
  linear_combination -(v i)*hκ+(v ((finRotate ℓ).symm i)+v (finRotate ℓ i))*hρ

theorem mul_sum_abs_le_sum_abs_cyclicInnovationMatrix {ρ : ℝ} {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (1-|ρ|)*(∑ i, |v i|) ≤ ∑ i, |(cyclicInnovationMatrix ρ ℓ *ᵥ v) i| := by
  have h (i : Fin ℓ) : |v i| ≤ |(cyclicInnovationMatrix ρ ℓ *ᵥ v) i|+|ρ| * |v ((finRotate ℓ).symm i)| := by
    rw [cyclicInnovationMatrix_mulVec]
    have := abs_add_le (v i-ρ*v ((finRotate ℓ).symm i)) (ρ*v ((finRotate ℓ).symm i))
    rwa [sub_add_cancel,abs_mul] at this
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ h i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    Equiv.sum_comp (finRotate ℓ).symm (fun i ↦ |v i|)] at hSum
  linarith only [hSum]

theorem isUnit_cyclicInnovationMatrix {ρ : ℝ} (hρ : |ρ| < 1) (ℓ : ℕ) :
    IsUnit (cyclicInnovationMatrix ρ ℓ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have hZero : cyclicInnovationMatrix ρ ℓ *ᵥ (u-v) = 0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  have hBound := mul_sum_abs_le_sum_abs_cyclicInnovationMatrix (ρ:=ρ) (u-v)
  rw [hZero] at hBound
  simp only [Pi.zero_apply,abs_zero,Finset.sum_const_zero] at hBound
  have hSum : (∑ i, |(u-v) i|) ≤ 0 :=
    nonpos_of_mul_nonpos_right hBound (sub_pos.mpr hρ)
  funext i
  have hPoint := Finset.single_le_sum (fun j _ ↦ abs_nonneg ((u-v) j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hPoint.trans hSum) (abs_nonneg _)))

theorem sum_abs_cyclicInnovationMatrix_inverse_le {ρ : ℝ} (hρ : |ρ| < 1)
    {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, |((cyclicInnovationMatrix ρ ℓ)⁻¹ *ᵥ v) i|) ≤
      (∑ i, |v i|)/(1-|ρ|) := by
  have h := mul_sum_abs_le_sum_abs_cyclicInnovationMatrix (ρ:=ρ) ((cyclicInnovationMatrix ρ ℓ)⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_cyclicInnovationMatrix hρ ℓ)),Matrix.one_mulVec] at h
  exact (le_div_iff₀ (sub_pos.mpr hρ)).mpr (by simpa only [mul_comm] using h)

end NHBandPoisson
