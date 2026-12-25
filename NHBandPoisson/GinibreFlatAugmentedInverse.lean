module

public import NHBandPoisson.GinibreFlatEdgeInverse
public import NHBandPoisson.GinibreBlockSchurInverseNorm

/-! Uniform bulk norm bounds for the flat augmented operator in Lemma 11.33. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" n => Matrix (Fin n) (Fin n) ℂ

def ginibreFlatAugmentedSiteEdge (n : ℕ) (a : ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (((1-‖a‖^2:ℝ):ℂ) • (1:M n))
    (a • ginibreFlatEdgeTheta n) ((-star a) • (ginibreFlatEdgeTheta n)ᴴ)
    (ginibreFlatEdgeKernel n)

theorem l2_norm_ginibreFlatAugmentedSiteEdge_le (l : ℕ) (a : ℂ) (ha : ‖a‖^2<1) :
    ‖ginibreFlatAugmentedSiteEdge (l+1) a‖≤3 := by
  have ha₀ : ‖a‖≤1 := by nlinarith [norm_nonneg a]
  have hr : 0≤1-‖a‖^2 := sub_nonneg.mpr ha.le
  have hθ := l2_norm_ginibreFlatEdgeTheta_le l
  have hK := l2_norm_ginibreFlatEdgeKernel_le l
  unfold ginibreFlatAugmentedSiteEdge
  refine (l2_norm_ginibreFromBlocks_le _ _ _ _).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr,norm_one,mul_one,
    norm_neg,Complex.star_def,Complex.norm_conj,Matrix.l2_opNorm_conjTranspose]
  have hh : ‖a‖*‖ginibreFlatEdgeTheta (l+1)‖≤2/3 :=
    (mul_le_mul ha₀ hθ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [sq_nonneg ‖a‖]

theorem isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
    (l : ℕ) (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det ∧
      ‖(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹‖ ≤
        (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2) := by
  let q := ‖a‖^2
  let r := 1-q
  let Θ := ginibreFlatEdgeTheta (l+1)
  let K := ginibreFlatEdgeKernel (l+1)
  let A := (r:ℂ) • (1:M (l+1))
  let B := a • Θ
  let C := (-star a) • Θᴴ
  let invA := (r:ℂ)⁻¹ • (1:M (l+1))
  have hq : 0≤q := sq_nonneg _
  have hr : 0<r := hδ.trans_le ha
  have hq₁ : q<1 := sub_pos.mp hr
  have ha₁ : ‖a‖≤1 := by dsimp [q] at hq₁; nlinarith [norm_nonneg a]
  have hθ : ‖Θ‖≤2/3 := l2_norm_ginibreFlatEdgeTheta_le l
  have hc : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hAi : A*invA=1 := by
    simp only [A,invA,Matrix.mul_smul,Matrix.mul_one,smul_smul,
      inv_mul_cancel₀ hc,one_smul]
  have hA : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAi
  have hInv : A⁻¹=invA := Matrix.inv_eq_right_inv hAi
  have hAA : a*star a=(q:ℂ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hs : a*((r:ℂ)⁻¹*star a)=((q/r:ℝ):ℂ) := by
    calc
      _ = (a*star a)*(r:ℂ)⁻¹ := by ring
      _ = _ := by rw [hAA]; push_cast; ring
  have hS : K-C*A⁻¹*B=ginibreFlatEdgeSchur (l+1) q := by
    rw [hInv]
    unfold C invA B
    simp only [neg_smul,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_neg,smul_smul,hs,sub_neg_eq_add]
    rfl
  have hS' : IsUnit (K-C*A⁻¹*B).det := by
    rw [hS]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (posDef_ginibreFlatEdgeSchur (l+1) hq hq₁).isUnit
  have hIA : ‖A⁻¹‖=r⁻¹ := by
    rw [hInv]
    simp [invA,norm_smul,Real.norm_of_nonneg hr.le]
  have hIAδ : ‖A⁻¹‖≤δ⁻¹ := by
    rw [hIA]
    exact (inv_le_inv₀ hr hδ).mpr ha
  have hB : ‖B‖≤2/3 := by
    rw [show ‖B‖=‖a‖*‖Θ‖ by simp [B,norm_smul]]
    exact (mul_le_mul ha₁ hθ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hC : ‖C‖=‖B‖ := by
    simp [B,C,norm_smul,Matrix.l2_opNorm_conjTranspose]
  have hAB : ‖A⁻¹*B‖≤(2/3)*δ⁻¹ :=
    (norm_mul_le _ _).trans ((mul_le_mul hIAδ hB (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  have hCA : ‖C*A⁻¹‖≤(2/3)*δ⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul (hC.trans_le hB) hIAδ (norm_nonneg _) (by norm_num))
  have hIS : ‖(K-C*A⁻¹*B)⁻¹‖≤9/2 := by
    rw [hS]
    exact l2_norm_inv_ginibreFlatEdgeSchur_le l hq hq₁
  obtain ⟨hu,hn⟩ := isUnit_det_and_l2_norm_inv_ginibreFromBlocks_le A B C K hA hS'
  refine ⟨hu,hn.trans ?_⟩
  calc
    _ ≤ (2+(2/3)*δ⁻¹)*(δ⁻¹+9/2)*(2+(2/3)*δ⁻¹) := by gcongr
    _ = _ := by ring

end NHBandPoisson
