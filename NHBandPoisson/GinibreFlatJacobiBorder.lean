module

public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm
public import NHBandPoisson.GinibreFrameNormalAverage

/-! The flat Jacobi border is the normal-mode restriction of the inverse
flat augmented operator. Its determinant is bounded away from zero. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "U" => Unit ⊕ Unit

def ginibreFlatNormalVector (l : ℕ) : Matrix (Fin (l+1)) Unit ℂ :=
  fun _ _ ↦ ((Real.sqrt (l+1:ℝ))⁻¹:ℝ)

private theorem ginibre_permMatrix_mul_flatNormalVector (l : ℕ) (p : Equiv.Perm (Fin (l+1))) :
    p.permMatrix ℂ*ginibreFlatNormalVector l=ginibreFlatNormalVector l := by
  ext i j
  simp [Matrix.mul_apply,Equiv.Perm.permMatrix,ginibreFlatNormalVector]

private theorem ginibreFlatNormalVector_gram (l : ℕ) :
    (ginibreFlatNormalVector l)ᴴ*ginibreFlatNormalVector l=1 := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,ginibreFlatNormalVector,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Matrix.one_apply_eq]
  have he : (l+1:ℝ)*((Real.sqrt (l+1:ℝ))⁻¹*(Real.sqrt (l+1:ℝ))⁻¹)=1 := by
    rw [← mul_inv,← pow_two,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  have h := congrArg Complex.ofReal he
  push_cast at h ⊢
  exact h

def ginibreFlatPairedNormalVector (l : ℕ) : Matrix (Fin (l+1) ⊕ Fin (l+1)) U ℂ :=
  let v := ginibreFlatNormalVector l
  Matrix.fromBlocks v 0 0 v

theorem ginibreFlatPairedNormalVector_gram (l : ℕ) :
    (ginibreFlatPairedNormalVector l)ᴴ*ginibreFlatPairedNormalVector l=1 := by
  simp only [ginibreFlatPairedNormalVector,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply,ginibreFlatNormalVector_gram,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,Matrix.fromBlocks_one]

private theorem ginibreFlatEdgeTheta_mul_normalVector (l : ℕ) :
    ginibreFlatEdgeTheta (l+1)*ginibreFlatNormalVector l=0 ∧
      (ginibreFlatEdgeTheta (l+1))ᴴ*ginibreFlatNormalVector l=0 := by
  have hF : ginibreForwardShiftComplex (l+1)*ginibreFlatNormalVector l=ginibreFlatNormalVector l :=
    ginibre_permMatrix_mul_flatNormalVector l _
  have hF' : (ginibreForwardShiftComplex (l+1)).transpose*ginibreFlatNormalVector l=
      ginibreFlatNormalVector l := by
    rw [ginibreForwardShiftComplex,Matrix.transpose_permMatrix]
    exact ginibre_permMatrix_mul_flatNormalVector l _
  have hF'' : ((ginibreForwardShiftComplex (l+1)).transpose)ᴴ=ginibreForwardShiftComplex (l+1) := by
    simp only [ginibreForwardShiftComplex,Matrix.transpose_permMatrix,Matrix.conjTranspose_permMatrix,inv_inv]
  constructor
  · rw [ginibreFlatEdgeTheta,Matrix.smul_mul,Matrix.sub_mul,hF',Matrix.one_mul,sub_self,smul_zero]
  · rw [ginibreFlatEdgeTheta,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.smul_mul,Matrix.sub_mul,hF'',hF,Matrix.one_mul,sub_self,smul_zero]

private theorem ginibreFlatEdgeKernel_mul_normalVector (l : ℕ) :
    ginibreFlatEdgeKernel (l+1)*ginibreFlatNormalVector l=(2/3:ℂ) • ginibreFlatNormalVector l := by
  have hF : ginibreForwardShiftComplex (l+1)*ginibreFlatNormalVector l=ginibreFlatNormalVector l :=
    ginibre_permMatrix_mul_flatNormalVector l _
  have hF' : (ginibreForwardShiftComplex (l+1)).transpose*ginibreFlatNormalVector l=
      ginibreFlatNormalVector l := by
    rw [ginibreForwardShiftComplex,Matrix.transpose_permMatrix]
    exact ginibre_permMatrix_mul_flatNormalVector l _
  let v := ginibreFlatNormalVector l
  have hA : ginibreCycleAveragingComplex (l+1)*v=v := by
    rw [ginibreCycleAveragingComplex,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,hF,hF']
    change (1/3:ℂ) • (v+v+v)=v
    have he : v+v+v=(3:ℂ) • v := by
      rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]
    rw [he,smul_smul]
    norm_num
  rw [ginibreFlatEdgeKernel,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,hA]
  change (1/3:ℝ) • (v+v)=(2/3:ℂ) • v
  rw [← two_smul ℂ v,← smul_assoc,Complex.real_smul]
  norm_num

set_option maxHeartbeats 4100000 in
theorem ginibreFlatPairedNormalVector_inverse_compress (a : ℂ) {δ : ℝ}
    (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let V := ginibreFlatPairedNormalVector l
    let d : ℂ := ((1-‖a‖^2:ℝ):ℂ)
    Vᴴ*G⁻¹*V=Matrix.fromBlocks (d⁻¹ • (1:Matrix Unit Unit ℂ)) 0 0 ((3/2:ℂ) • (1:Matrix Unit Unit ℂ)) := by
  intro G V d
  let D := Matrix.fromBlocks (d • (1:Matrix Unit Unit ℂ)) 0 0 ((2/3:ℂ) • (1:Matrix Unit Unit ℂ))
  let E := Matrix.fromBlocks (d⁻¹ • (1:Matrix Unit Unit ℂ)) 0 0 ((3/2:ℂ) • (1:Matrix Unit Unit ℂ))
  have hd : d≠0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le ha).ne'
  have hDE : D*E=1 := by
    simp only [D,E,Matrix.fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,smul_smul,mul_inv_cancel₀ hd,inv_mul_cancel₀ hd,one_smul]
    norm_num [Matrix.fromBlocks_one]
  obtain ⟨hθ,hθ'⟩ := ginibreFlatEdgeTheta_mul_normalVector l
  have hGV : G*V=V*D := by
    simp only [G,V,ginibreFlatAugmentedSiteEdge,ginibreFlatPairedNormalVector,D,d,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,
      zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,hθ,hθ',smul_zero,
      ginibreFlatEdgeKernel_mul_normalVector]
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hV : Vᴴ*V=1 := ginibreFlatPairedNormalVector_gram l
  have hInv : G⁻¹*V=V*E := by
    calc
      _ = G⁻¹*(G*V*E) := by rw [hGV,Matrix.mul_assoc,hDE,Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc G⁻¹,← Matrix.mul_assoc G⁻¹,Matrix.nonsing_inv_mul _ hG,Matrix.one_mul]
  rw [Matrix.mul_assoc,hInv,← Matrix.mul_assoc,hV,Matrix.one_mul]

variable {X : Type*} [Fintype X] [DecidableEq X]

def ginibreFlatJacobiTensorNormals (l : ℕ) (X : Type*) [Fintype X] [DecidableEq X] :
    Matrix ((Fin (l+1) ⊕ Fin (l+1))×X) ((Unit⊕Unit)×X) ℂ :=
  ginibreFlatPairedNormalVector l ⊗ₖ (1:Matrix X X ℂ)

theorem ginibreFlatJacobiTensorNormals_gram (l : ℕ) :
    (ginibreFlatJacobiTensorNormals l X)ᴴ*ginibreFlatJacobiTensorNormals l X=1 := by
  unfold ginibreFlatJacobiTensorNormals
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ginibreFlatPairedNormalVector_gram,Matrix.mul_one,Matrix.one_kronecker_one]

set_option maxHeartbeats 3500000 in
theorem det_ginibreFlatJacobiTensorNormals (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:Matrix X X ℂ)
    let V := ginibreFlatJacobiTensorNormals l X
    let d : ℂ := ((1-‖a‖^2:ℝ):ℂ)
    (Vᴴ*C⁻¹*V).det=((3/2:ℂ)*d⁻¹)^(Fintype.card X) := by
  intro G C V d
  let W := ginibreFlatPairedNormalVector l
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hi : C⁻¹=G⁻¹ ⊗ₖ (1:Matrix X X ℂ) := (ginibreKronecker_one_det_inv G hG).2
  have hV : V=W ⊗ₖ (1:Matrix X X ℂ) := rfl
  rw [hi,hV,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    show Wᴴ*G⁻¹*W=_ from ginibreFlatPairedNormalVector_inverse_compress a hδ ha,
    Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul,Matrix.det_smul,Matrix.det_one,Fintype.card_unit,pow_one,pow_one,mul_one,mul_one,mul_comm d⁻¹]

theorem one_le_norm_det_ginibreFlatJacobiTensorNormals (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:Matrix X X ℂ)
    let V := ginibreFlatJacobiTensorNormals l X
    1≤‖(Vᴴ*C⁻¹*V).det‖ := by
  intro G C V
  rw [show (Vᴴ*C⁻¹*V).det=((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^(Fintype.card X) from
    det_ginibreFlatJacobiTensorNormals a hδ ha,norm_pow,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hδ.le.trans ha)]
  apply one_le_pow₀
  have hd : (1-‖a‖^2:ℝ)≤1 := by linarith only [sq_nonneg ‖a‖]
  have hI : 1≤(1-‖a‖^2:ℝ)⁻¹ := (one_le_inv₀ (hδ.trans_le ha)).mpr hd
  exact (by norm_num : (1:ℝ)≤‖(3/2:ℂ)‖).trans (le_mul_of_one_le_right (norm_nonneg _) hI)

end NHBandPoisson
