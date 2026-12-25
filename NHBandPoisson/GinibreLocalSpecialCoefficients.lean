module

public import NHBandPoisson.GinibreRelativeEdgeVariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! The site-edge regression and edge covariance are explicit continuous
functions of the two relative frame matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F K : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F ⊕ F) (F ⊕ F) ℂ

def ginibreLocalSpecialWeight (g h : M) : M :=
  ginibreTripleWeight (g*gᴴ) 1 (h*hᴴ)

def ginibreLocalSpecialThetaLeft (g h : M) : M :=
  (1/3:ℂ) • ((ginibreLocalSpecialWeight g h)⁻¹*g)

def ginibreLocalSpecialThetaRight (g h : M) : M :=
  (-1/3:ℂ) • ((ginibreLocalSpecialWeight g h)⁻¹*(h*hᴴ))

def ginibreLocalSpecialEdgeCovariance (g h : M) : P :=
  let G := h*hᴴ
  let Z := Matrix.fromCols (-g) G
  (1/3:ℂ) • Matrix.fromBlocks 1 0 0 G -
    (1/9:ℂ) • (Zᴴ*(ginibreLocalSpecialWeight g h)⁻¹*Z)

theorem ginibreLocalSpecialThetaLeft_relative (B C D : M) (hC : IsUnit C.det) :
    ginibreLocalSpecialThetaLeft (C⁻¹*B) (C⁻¹*D)=
      (1/3:ℂ) • (Cᴴ*(ginibreTripleWeight (B*Bᴴ) (C*Cᴴ) (D*Dᴴ))⁻¹*B) := by
  rw [ginibreTripleRelativeTheta_prev B C D hC]
  rfl

theorem ginibreLocalSpecialThetaRight_relative (B C D : M) (hC : IsUnit C.det) :
    ginibreLocalSpecialThetaRight (C⁻¹*B) (C⁻¹*D)=
      (-1/3:ℂ) • (Cᴴ*(ginibreTripleWeight (B*Bᴴ) (C*Cᴴ) (D*Dᴴ))⁻¹*(D*Dᴴ)*C⁻¹ᴴ) := by
  rw [ginibreTripleRelativeTheta_next B C D hC]
  rfl

omit [Fintype F] [DecidableEq F] in
private theorem ginibre_stacked_conjTranspose (s t : Matrix F K ℂ) :
    (Matrix.fromRows s t)ᴴ=Matrix.fromCols sᴴ tᴴ := by
  ext i (j|j) <;> rfl

omit [DecidableEq F] in
private theorem ginibre_stacked_block_mul (s t : Matrix F K ℂ) (B C : M) :
    Matrix.fromBlocks B 0 0 C*Matrix.fromRows s t=Matrix.fromRows (B*s) (C*t) := by
  change Matrix.fromRows (Matrix.fromCols B (0:M)) (Matrix.fromCols (0:M) C)*
    Matrix.fromRows s t=_
  rw [Matrix.fromRows_mul,Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows,
    Matrix.zero_mul,Matrix.zero_mul,add_zero,zero_add]

theorem ginibreLocalSpecialEdgeCovariance_form (B C D : M) (s t : Matrix F K ℂ) :
    (Matrix.fromRows s t)ᴴ*ginibreLocalSpecialEdgeCovariance (C⁻¹*B) (C⁻¹*D)*
      Matrix.fromRows s t=ginibreRelativeEdgeVariance B C D s t := by
  let g := C⁻¹*B
  let h := C⁻¹*D
  let G := h*hᴴ
  let Z := Matrix.fromCols (-g) G
  let f := Matrix.fromRows s t
  let S := ginibreRelativeTripleWeight B C D
  have hZ : Z*f= -(g*s)+G*t := by
    simp only [Z,f,Matrix.fromCols_mul_fromRows,Matrix.neg_mul]
  have hDiag : fᴴ*(Matrix.fromBlocks 1 0 0 G)*f=sᴴ*s+tᴴ*G*t := by
    rw [Matrix.mul_assoc,show f=Matrix.fromRows s t from rfl,ginibre_stacked_block_mul,
      Matrix.one_mul,ginibre_stacked_conjTranspose,Matrix.fromCols_mul_fromRows]
    rw [Matrix.mul_assoc tᴴ G t]
  have hQuad : fᴴ*(Zᴴ*S⁻¹*Z)*f=(Z*f)ᴴ*S⁻¹*(Z*f) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change fᴴ*((1/3:ℂ) • Matrix.fromBlocks 1 0 0 G-(1/9:ℂ) • (Zᴴ*S⁻¹*Z))*f=_
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,hDiag,hQuad,hZ]
  rfl

@[simp] theorem ginibreLocalSpecialWeight_flat : ginibreLocalSpecialWeight (1:M) 1=1 := by
  unfold ginibreLocalSpecialWeight ginibreTripleWeight
  simp only [Matrix.conjTranspose_one,Matrix.one_mul]
  have h : ((1:M)+(1:M)+1)=(3:ℂ) • (1:M) := by
    rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]
  rw [h,smul_smul]
  norm_num

@[simp] theorem ginibreLocalSpecialThetaLeft_flat :
    ginibreLocalSpecialThetaLeft (1:M) 1=(1/3:ℂ) • (1:M) := by
  simp [ginibreLocalSpecialThetaLeft]

@[simp] theorem ginibreLocalSpecialThetaRight_flat :
    ginibreLocalSpecialThetaRight (1:M) 1=(-1/3:ℂ) • (1:M) := by
  simp [ginibreLocalSpecialThetaRight]

theorem ginibreLocalSpecialEdgeCovariance_flat :
    ginibreLocalSpecialEdgeCovariance (1:M) 1=
      Matrix.fromBlocks ((2/9:ℂ) • (1:M)) ((1/9:ℂ) • (1:M))
        ((1/9:ℂ) • (1:M)) ((2/9:ℂ) • (1:M)) := by
  let Z := Matrix.fromCols (-(1:M)) (1:M)
  have hZ : Zᴴ*Z=Matrix.fromBlocks (1:M) (-1) (-1) 1 := by
    have hs (s t : M) : (Matrix.fromCols s t)ᴴ=Matrix.fromRows sᴴ tᴴ := by
      ext (i|i) j <;> rfl
    have hZA : Zᴴ=Matrix.fromRows (-(1:M)) (1:M) := by
      unfold Z
      rw [hs,Matrix.conjTranspose_neg,Matrix.conjTranspose_one]
    rw [hZA,show Z=Matrix.fromCols (-(1:M)) (1:M) from rfl,Matrix.fromRows_mul_fromCols]
    simp
  have h : (1/3:ℂ) • (1:M)-(1/9:ℂ) • (1:M)=(2/9:ℂ) • (1:M) := by
    rw [← sub_smul]
    norm_num
  have hn : (0:M)-(1/9:ℂ) • (-(1:M))=(1/9:ℂ) • (1:M) := by simp
  unfold ginibreLocalSpecialEdgeCovariance
  simp only [Matrix.conjTranspose_one,ginibreLocalSpecialWeight_flat,
    inv_one,Matrix.mul_one]
  change (1/3:ℂ) • Matrix.fromBlocks (1:M) 0 0 1-(1/9:ℂ) • (Zᴴ*Z)=_
  rw [hZ]
  ext (i|i) (j|j) <;>
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,smul_zero] <;>
    first | exact congrArg (fun A : M ↦ A i j) h | exact congrArg (fun A : M ↦ A i j) hn

theorem continuous_ginibreLocalSpecialWeight :
    Continuous (fun p : M × M ↦ ginibreLocalSpecialWeight p.1 p.2) := by
  unfold ginibreLocalSpecialWeight ginibreTripleWeight
  exact (continuous_const_smul (1/3:ℂ)).comp (((continuous_fst.matrix_mul
    continuous_fst.matrix_conjTranspose).add continuous_const).add
    (continuous_snd.matrix_mul continuous_snd.matrix_conjTranspose))

private theorem continuousAt_ginibreLocalSpecialWeight_inv :
    ContinuousAt (fun p : M × M ↦ (ginibreLocalSpecialWeight p.1 p.2)⁻¹) (1,1) := by
  refine (continuousAt_matrix_inv _ ?_).comp continuous_ginibreLocalSpecialWeight.continuousAt
  rw [ginibreLocalSpecialWeight_flat,Matrix.det_one]
  change ContinuousAt (Ring.inverse : ℂ → ℂ) (1:ℂ)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (one_ne_zero : (1:ℂ)≠0)

theorem continuousAt_ginibreLocalSpecialThetaLeft :
    ContinuousAt (fun p : M × M ↦ ginibreLocalSpecialThetaLeft p.1 p.2) (1,1) :=
  (continuous_const_smul (1/3:ℂ)).continuousAt.comp
    (continuousAt_ginibreLocalSpecialWeight_inv.mul continuous_fst.continuousAt)

theorem continuousAt_ginibreLocalSpecialThetaRight :
    ContinuousAt (fun p : M × M ↦ ginibreLocalSpecialThetaRight p.1 p.2) (1,1) :=
  (continuous_const_smul (-1/3:ℂ)).continuousAt.comp
    (continuousAt_ginibreLocalSpecialWeight_inv.mul
      (continuous_snd.matrix_mul continuous_snd.matrix_conjTranspose).continuousAt)

theorem continuousAt_ginibreLocalSpecialEdgeCovariance :
    ContinuousAt (fun p : M × M ↦ ginibreLocalSpecialEdgeCovariance p.1 p.2) (1,1) := by
  let G (p : M × M) := p.2*p.2ᴴ
  let Z (p : M × M) := Matrix.fromCols (-p.1) (G p)
  have hG : Continuous G := continuous_snd.matrix_mul continuous_snd.matrix_conjTranspose
  have hZ : Continuous Z := by
    apply continuous_matrix
    intro i j
    cases j with
    | inl j => exact continuous_fst.neg.matrix_elem _ _
    | inr j => exact hG.matrix_elem _ _
  have hA : Continuous (fun p : M × M ↦
      (1/3:ℂ) • Matrix.fromBlocks (1:M) 0 0 (G p)) :=
    (continuous_const_smul _).comp
      (continuous_const.matrix_fromBlocks continuous_const continuous_const hG)
  let A (p : M × (M × M)) :=
    (Z p.2)ᴴ*p.1*Z p.2
  have hB : Continuous A := by
    unfold A
    exact (((hZ.comp continuous_snd).matrix_conjTranspose.matrix_mul continuous_fst).matrix_mul
      (hZ.comp continuous_snd))
  have hC := hB.continuousAt.comp
    (continuousAt_ginibreLocalSpecialWeight_inv.prodMk continuous_id.continuousAt)
  exact hA.continuousAt.sub ((continuous_const_smul (1/9:ℂ)).continuousAt.comp hC)

end NHBandPoisson
