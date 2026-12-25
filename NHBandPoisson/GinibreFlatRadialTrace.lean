module

public import NHBandPoisson.GinibreFlatAugmentedInverse
public import NHBandPoisson.GinibreBandedInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! At the flat field, the radial linear perturbation contracts against
the scalar site-edge inverse as a constant times the summed trace. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => (J⊕J)
local notation "I" => Fin k
local notation "F" => (I×I)
local notation "M" => Matrix I I ℂ
local notation "A" => Matrix S S ℂ
local notation "B" => Matrix (S×F) (S×F) ℂ

theorem ginibreFlatAugmentedSiteEdge_addRight (a : ℂ) (t : J) :
    let e := Equiv.sumCongr (Equiv.addRight t) (Equiv.addRight t)
    (ginibreFlatAugmentedSiteEdge (l+1) a).submatrix e e=
      ginibreFlatAugmentedSiteEdge (l+1) a := by
  intro e
  have hShift (i j : J) : ginibreForwardShiftComplex (l+1) (i+t) (j+t)=
      ginibreForwardShiftComplex (l+1) i j := by
    unfold ginibreForwardShiftComplex Equiv.Perm.permMatrix
    simp [finRotate_apply,add_right_comm i t 1]
  have hOne (i j : J) : (1:Matrix J J ℂ) (i+t) (j+t)=(1:Matrix J J ℂ) i j := by
    simp [Matrix.one_apply]
  ext (i|i) (j|j) <;>
    simp [e,Equiv.coe_addRight,ginibreFlatAugmentedSiteEdge,ginibreFlatEdgeKernel,
      ginibreFlatEdgeTheta,ginibreCycleAveragingComplex,hShift,hOne]

theorem ginibreFlatAugmentedSiteEdge_inv_upper_diag_eq (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (i : J) :
    (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl i) (.inl i)=
      (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl 0) (.inl 0) := by
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let e := Equiv.sumCongr (Equiv.addRight i) (Equiv.addRight i)
  have hG : G.submatrix e e=G := ginibreFlatAugmentedSiteEdge_addRight a i
  have h := congrArg (fun H : A ↦ H.submatrix e e) (Matrix.mul_nonsing_inv G hA)
  rw [← Matrix.submatrix_mul_equiv G G⁻¹ e e e,Matrix.submatrix_one_equiv,hG] at h
  have hi : G⁻¹=G⁻¹.submatrix e e := Matrix.inv_eq_right_inv h
  have he := congrArg (fun H : A ↦ H (.inl 0) (.inl 0)) hi
  have h0 : e (.inl 0)=Sum.inl i := by change Sum.inl (0+i)=Sum.inl i; rw [zero_add]
  change G⁻¹ (.inl 0) (.inl 0)=G⁻¹ (e (.inl 0)) (e (.inl 0)) at he
  rw [h0] at he
  exact he.symm

def ginibreFlatRadialLinearPerturbation (σ : J → M) : B :=
  ∑ i : J, Matrix.single (Sum.inl i:S) (.inl i) (1:ℂ) ⊗ₖ ((1:M) ⊗ₖ σ i)

theorem trace_ginibreFlatRadialLinearPerturbation (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (σ : J → M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C : B := G ⊗ₖ (1:Matrix F F ℂ)
    (C⁻¹*ginibreFlatRadialLinearPerturbation σ).trace =
      ((k:ℂ)*G⁻¹ (.inl 0) (.inl 0))*(∑ i, (σ i).trace) := by
  intro G C
  have hInv : C⁻¹=G⁻¹ ⊗ₖ (1:Matrix F F ℂ) := by
    apply Matrix.inv_eq_right_inv
    change (G ⊗ₖ (1:Matrix F F ℂ))*(G⁻¹ ⊗ₖ (1:Matrix F F ℂ))=1
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_nonsing_inv _ hA,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hInv,ginibreFlatRadialLinearPerturbation,Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,
    Matrix.trace_mul_single,Matrix.trace_kronecker]
  simp only [Matrix.trace_one,Fintype.card_fin,show MulOpposite.op (1:ℂ)=(1:ℂᵐᵒᵖ) from rfl,one_smul]
  rw [show G⁻¹ (.inl i) (.inl i)=G⁻¹ (.inl 0) (.inl 0) from
    ginibreFlatAugmentedSiteEdge_inv_upper_diag_eq a hA i]
  ring

theorem norm_ginibreFlatRadialTraceCoefficient_le (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    ‖(k:ℂ)*G⁻¹ (.inl 0) (.inl 0)‖≤(k:ℝ)*((2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)) := by
  intro G
  rw [norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  exact (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).2

theorem ginibreFlatAugmentedSiteEdge_inv_upper_diag_real (a : ℂ) (i : J) :
    ((ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl i) (.inl i)).im=0 := by
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let s : S → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let D : A := Matrix.diagonal s
  let K := ginibreFlatEdgeKernel (l+1)
  let E := (2/9:ℝ) • (1:Matrix J J ℂ)
  have hE : E.IsHermitian := Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial _))
  have hK : K.IsHermitian := by
    have hP : (K-E).PosSemidef := by
      unfold K E
      rw [ginibreFlatEdgeKernel_sub_gap]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num : 0≤(1/9:ℝ))
    rw [show K=(K-E)+E by abel]
    exact hP.isHermitian.add hE
  have hD : D*D=1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    have h (p : S) : s p*s p=1 := by cases p <;> simp [s]
    simp only [h,Matrix.diagonal_one]
  have he : Gᴴ=D*G*D := by
    have hK' (p q : J) : conj (ginibreFlatEdgeKernel (l+1) q p)=ginibreFlatEdgeKernel (l+1) p q :=
      hK.apply p q
    have hOne (p q : J) : conj ((1:Matrix J J ℂ) q p)=(1:Matrix J J ℂ) p q := by
      simp [Matrix.one_apply,eq_comm]
    unfold D
    ext (p|p) (q|q) <;>
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul] <;>
      simp [s,G,ginibreFlatAugmentedSiteEdge,hOne,hK']
  have hI : (G⁻¹)ᴴ=D*G⁻¹*D := by
    rw [Matrix.conjTranspose_nonsing_inv,he,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      show D⁻¹=D from Matrix.inv_eq_right_inv hD,Matrix.mul_assoc]
  have hi := congrArg (fun H : A ↦ H (.inl i) (.inl i)) hI
  change (conj (G⁻¹ (.inl i) (.inl i)))=(D*G⁻¹*D) (.inl i) (.inl i) at hi
  unfold D at hi
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hi
  simp only [s,Sum.elim_inl,mul_one,one_mul] at hi
  have h := congrArg Complex.im hi
  rw [Complex.conj_im] at h
  change (G⁻¹ (.inl i) (.inl i)).im=0
  linarith only [h]

end NHBandPoisson
