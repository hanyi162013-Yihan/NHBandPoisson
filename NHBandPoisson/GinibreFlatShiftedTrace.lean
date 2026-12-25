module

public import NHBandPoisson.GinibreFlatRadialTrace
public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm

/-! The trace against the flat inverse depends only on the summed
internal traces of the perturbations at each fixed site offset. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "A" => Matrix S S ℂ
local notation "B" => Matrix (S × X) (S × X) ℂ
local notation "M" => Matrix X X ℂ

/-- The site or edge copy of the same cyclic block index. -/
def ginibreSiteEdgeLabel (site : Bool) (i : J) : S :=
  if site then .inl i else .inr i

theorem ginibreFlatAugmentedSiteEdge_inv_addRight (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (t : J) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let e := Equiv.sumCongr (Equiv.addRight t) (Equiv.addRight t)
    G⁻¹.submatrix e e=G⁻¹ := by
  intro G e
  have hG : G.submatrix e e=G := ginibreFlatAugmentedSiteEdge_addRight a t
  have h := congrArg (fun C : A ↦ C.submatrix e e) (Matrix.mul_nonsing_inv G hA)
  rw [← Matrix.submatrix_mul_equiv G G⁻¹ e e e,Matrix.submatrix_one_equiv,hG] at h
  exact (Matrix.inv_eq_right_inv h).symm

theorem ginibreFlatAugmentedSiteEdge_inv_offset (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (s t : Bool) (i d : J) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    G⁻¹ (ginibreSiteEdgeLabel t (i+d)) (ginibreSiteEdgeLabel s i)=
      G⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0) := by
  intro G
  let e := Equiv.sumCongr (Equiv.addRight i) (Equiv.addRight i)
  have he (b : Bool) (p : J) : e (ginibreSiteEdgeLabel b p)=ginibreSiteEdgeLabel b (p+i) := by
    cases b <;> rfl
  have hEq : G⁻¹.submatrix e e=G⁻¹ := ginibreFlatAugmentedSiteEdge_inv_addRight a hA i
  have h := congrArg (fun Q : A ↦ Q (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)) hEq
  change G⁻¹ (e (ginibreSiteEdgeLabel t d)) (e (ginibreSiteEdgeLabel s 0))=_ at h
  simpa only [he,zero_add,add_comm d i] using h

def ginibreShiftedBlockPerturbation (s t : Bool) (d : J) (U : J → M) : B :=
  ∑ i : J, Matrix.single (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d)) (1:ℂ) ⊗ₖ U i

theorem trace_ginibreFlatShiftedBlockPerturbation (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (s t : Bool) (d : J) (U : J → M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C : B := G ⊗ₖ (1:M)
    (C⁻¹*ginibreShiftedBlockPerturbation s t d U).trace=
      G⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)*(∑ i, (U i).trace) := by
  intro G C
  have hInv : C⁻¹=G⁻¹ ⊗ₖ (1:M) := (ginibreKronecker_one_det_inv G hA).2
  rw [hInv,ginibreShiftedBlockPerturbation,Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.trace_mul_single]
  simp only [show MulOpposite.op (1:ℂ)=(1:ℂᵐᵒᵖ) from rfl,one_smul]
  rw [show G⁻¹ (ginibreSiteEdgeLabel t (i+d)) (ginibreSiteEdgeLabel s i)=
      G⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0) from
      ginibreFlatAugmentedSiteEdge_inv_offset a hA s t i d]

def ginibreSiteEdgeBlock (T : B) (i j : S) : M :=
  T.submatrix (fun x ↦ (i,x)) (fun x ↦ (j,x))

theorem trace_ginibreFlatInverse_mul_blocks (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (T : B) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C : B := G ⊗ₖ (1:M)
    (C⁻¹*T).trace=∑ i : S, ∑ j : S, G⁻¹ j i*(ginibreSiteEdgeBlock T i j).trace := by
  intro G C
  have hInv : C⁻¹=G⁻¹ ⊗ₖ (1:M) := (ginibreKronecker_one_det_inv G hA).2
  rw [hInv,Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

private def ginibreSiteEdgeLabelEquiv (l : ℕ) : Bool × Fin (l+1) ≃ (Fin (l+1) ⊕ Fin (l+1)) where
  toFun p := ginibreSiteEdgeLabel p.1 p.2
  invFun p := p.elim (fun i ↦ (true,i)) (fun i ↦ (false,i))
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro (i|i) <;> rfl

set_option maxHeartbeats 3700000 in
theorem trace_ginibreFlatInverse_mul_fixed_offsets (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (T : B) (D : Finset J)
    (hZero : ∀ (s t : Bool) (i d : J), d∉D →
      ginibreSiteEdgeBlock T (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d))=0) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C : B := G ⊗ₖ (1:M)
    (C⁻¹*T).trace=∑ s : Bool, ∑ t : Bool, ∑ d ∈ D,
      G⁻¹ (ginibreSiteEdgeLabel t d) (ginibreSiteEdgeLabel s 0)*
        (∑ i, (ginibreSiteEdgeBlock T (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d))).trace) := by
  intro G C
  rw [trace_ginibreFlatInverse_mul_blocks a hA T]
  let e := ginibreSiteEdgeLabelEquiv l
  let term (i j : S) := G⁻¹ j i*(ginibreSiteEdgeBlock T i j).trace
  change (∑ i, ∑ j, term i j)=_
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  have hMap (i : J) : (∑ j, term (e (s,i)) j) =
      ∑ t : Bool, ∑ j : J, term (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  simp_rw [hMap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hShift (i : J) : (∑ j, term (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j))=
      ∑ d ∈ D, term (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) ?_)
    intro d _ hd
    change term (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t (i+d))=0
    unfold term
    rw [hZero s t i d hd,Matrix.trace_zero,mul_zero]
  simp_rw [hShift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  rw [ginibreFlatAugmentedSiteEdge_inv_offset a hA s t i d]

end NHBandPoisson
