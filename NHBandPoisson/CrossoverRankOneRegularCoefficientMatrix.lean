module

public import NHBandPoisson.CrossoverRankOneLocalQuadraticCoefficients
public import NHBandPoisson.CrossoverRankOneRegularSiteEdge

/-! The Taylor coefficients assemble through the same shifted entries
as the original rank-one determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ
local notation "P" => Matrix (Fin 1) (Fin 1) ℂ
local notation "sM" => crossoverRankOneScalarMatrix
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneLocalIncrement (b y : J → ℝ) (i : J) : Fin 5 → ℝ :=
  ![b (prev i),b i,b (next i),y (prev i),y i]

def crossoverRankOneRegularMean (a : ℂ) (y : J → ℝ) (i : J) : ℂ :=
  1-(Complex.normSq a:ℂ)/crossoverRankOneAngularFactor (y (prev i)) (y i)

def crossoverRankOneRegularTermTemplate (l : ℕ) (j : Fin 9) :
    GinibreShiftedTensorTerm l (Fin 1) (Fin 1) :=
  ginibreRingScalarDeterminantTerms 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ ginibreSpecialFlatBlocks 1) (fun _ ↦ ginibreSpecialFlatBlocks 1) j

def crossoverRankOneRegularCoefficientMatrix (n : ℕ) :
    (Fin (n+1) → Fin 9 → ℂ) →ₗ[ℂ] Matrix (Fin (n+1) ⊕ Fin (n+1)) (Fin (n+1) ⊕ Fin (n+1)) ℂ where
  toFun f := ∑ j : Fin 9, ∑ i : Fin (n+1),
    let t := crossoverRankOneRegularTermTemplate n j
    Matrix.single (ginibreSiteEdgeLabel t.rowSite i) (ginibreSiteEdgeLabel t.colSite (i+t.offset)) (f i j)
  map_add' f g := by
    simp only [Pi.add_apply,Matrix.single_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,← Matrix.smul_single,Finset.smul_sum,RingHom.id_apply]

private theorem crossoverRankOneLocalBlocks_map (p x : ℝ) :
    let A := crossoverRankOneRealLocalCoefficients p x
    (ginibreSpecialActualBlocks (sM (Real.exp (-p/2):ℂ)) (sM (Real.exp (x/2):ℂ))).map
      (fun D ↦ D 0 0) =
        ⟨(A 0:ℂ),(A 1:ℂ),(A 2:ℂ),(A 3:ℂ),(A 4:ℂ),(A 5:ℂ)⟩ := by
  intro A
  rw [crossoverRankOneLocalCoefficients_eq]
  simp [A,crossoverRankOneRealLocalCoefficients]

set_option maxHeartbeats 650000 in
theorem crossoverRankOneRegularSiteEdge_eq_coefficients (hl : 3≤l+1) (a : ℂ)
    (b y : J → ℝ) :
    crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a =
      crossoverRankOneRegularCoefficientMatrix l
        (fun i ↦ crossoverRankOneRegularCoefficients (a,crossoverRankOneLocalIncrement b y i)) := by
  let g (i : J) := sM (Real.exp (-b (prev i)/2):ℂ)
  let h (i : J) := sM (Real.exp (b i/2):ℂ)
  let R (i : J) := sM (crossoverRankOneRegularMean a y i)
  let V (i : J) := sM (Complex.exp (-Complex.I*(y i:ℂ)))
  let A (i : J) := ginibreSpecialActualBlocks (g i) (h i)
  let B (_ : J) := ginibreSpecialFlatBlocks 1
  let T := ginibreRingScalarDeterminantTerms a R (fun _ ↦ 0) V (fun _ ↦ 0) A B
  let e := crossoverRankOneTensorEquiv l
  change (crossoverLocalGaugedAugmented g h R V a).submatrix
    (ginibreRingAugmentedTensorEquiv l 1 ∘ e) (ginibreRingAugmentedTensorEquiv l 1 ∘ e) = _
  rw [← Matrix.submatrix_submatrix,← sum_actual_crossoverLocalScalarDeterminantTerms hl
    a g h R (fun _ ↦ 0) V (fun _ ↦ 0) B]
  change (∑ j, (T j).actual).submatrix e e = _
  have hRead (i : J) :
      (A i).map (fun D ↦ D 0 0) =
        let F := crossoverRankOneRealLocalCoefficients (b (prev i)) (b i)
        ⟨(F 0:ℂ),(F 1:ℂ),(F 2:ℂ),(F 3:ℂ),(F 4:ℂ),(F 5:ℂ)⟩ :=
    crossoverRankOneLocalBlocks_map _ _
  have hTensor (i : J) (j : Fin 9) :
      (T j).tensor i (0,0) (0,0) =
        crossoverRankOneRegularCoefficients (a,crossoverRankOneLocalIncrement b y i) j := by
    have hL := congrArg GinibreSpecialLinearBlocks.leftMean (hRead i)
    have hR := congrArg GinibreSpecialLinearBlocks.rightMean (hRead i)
    have hL' := congrArg GinibreSpecialLinearBlocks.leftMean (hRead (next i))
    have hTL := congrArg GinibreSpecialLinearBlocks.topLeft (hRead (next i))
    have hTR := congrArg GinibreSpecialLinearBlocks.topRight (hRead (next i))
    have hBL := congrArg GinibreSpecialLinearBlocks.bottomLeft (hRead i)
    have hBR := congrArg GinibreSpecialLinearBlocks.bottomRight (hRead i)
    simp only [GinibreSpecialLinearBlocks.map] at hL hR hL' hTL hTR hBL hBR
    simp only [Equiv.symm_apply_apply,finRotate_apply] at hL' hTL hTR
    have hStar (r : ℝ) : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
    fin_cases j <;> simp [T,GinibreShiftedTensorTerm.tensor,ginibreRingScalarDeterminantTerms,
      smul_eq_mul,R,V,crossoverRankOneScalarMatrix,
      crossoverRankOneRegularCoefficients,crossoverRankOneLocalIncrement,
      crossoverRankOneRegularMean,hL,hR,hL',hTL,hTR,hBL,hBR,hStar,mul_assoc]
  have hLabel (j : Fin 9) :
      let t := T j
      let u := crossoverRankOneRegularTermTemplate l j
      t.rowSite=u.rowSite ∧ t.colSite=u.colSite ∧ t.offset=u.offset := by
    fin_cases j <;> exact ⟨rfl,rfl,rfl⟩
  ext p q
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,crossoverRankOneRegularCoefficientMatrix,
    LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let t := T j
  obtain ⟨hr,hc,hd⟩ := hLabel j
  simp only [GinibreShiftedTensorTerm.actual,GinibreShiftedTensorTerm.embed,
    ginibreShiftedBlockPerturbation,Matrix.sum_apply,e,crossoverRankOneTensorEquiv,Equiv.coe_fn_mk,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hTensor,hr,hc,hd]
  simp only [Matrix.single_apply]
  split_ifs <;> simp

theorem crossoverRankOneRegularCoefficients_zero_eq_flat (hl : 3≤l+1) (a : ℂ) (ha : ‖a‖≤1) :
    crossoverRankOneRegularCoefficientMatrix l (fun _ ↦ crossoverRankOneRegularCoefficients (a,0)) =
      ginibreFlatAugmentedSiteEdge (l+1) a := by
  have hEq := crossoverRankOneRegularSiteEdge_eq_coefficients hl a (0:J → ℝ) 0
  have hZero (i : J) : crossoverRankOneLocalIncrement (0:J → ℝ) 0 i=0 := by
    ext j
    fin_cases j <;> rfl
  simp only [hZero] at hEq
  rw [← hEq]
  obtain ⟨C,_,H⟩ := exists_crossoverRankOneRegularSiteEdge_norm_sub_flat_le
  have h := H l hl a (pow_le_one₀ (norm_nonneg _) ha) 0 0 (crossoverRankOneRegularMean a 0)
    (ρ:=0) le_rfl (by norm_num) (fun i ↦ by
      simp [crossoverRankOneRegularMean,crossoverRankOneAngularFactor,Complex.normSq_eq_norm_sq]
      norm_num)
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at h
  exact h

def crossoverRankOneSpatialEquiv (n : ℕ) : Fin (n+1) × Bool ≃ (Fin (n+1) ⊕ Fin (n+1)) where
  toFun i := ginibreSiteEdgeLabel i.2 i.1
  invFun i := i.elim (fun r ↦ (r,true)) (fun r ↦ (r,false))
  left_inv := by rintro ⟨i,s⟩; cases s <;> rfl
  right_inv := by rintro (i|i) <;> rfl

theorem crossoverRankOneRegularCoefficientMatrix_apply (f : J → Fin 9 → ℂ)
    (i j : J) (s t : Bool) :
    crossoverRankOneRegularCoefficientMatrix l f (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j)=
      ∑ c : Fin 9,
        let u := crossoverRankOneRegularTermTemplate l c
        if s=u.rowSite ∧ t=u.colSite ∧ j=i+u.offset then f i c else 0 := by
  simp only [crossoverRankOneRegularCoefficientMatrix,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  let u := crossoverRankOneRegularTermTemplate l c
  change (∑ k : J, Matrix.single (ginibreSiteEdgeLabel u.rowSite k)
    (ginibreSiteEdgeLabel u.colSite (k+u.offset)) (f k c) (ginibreSiteEdgeLabel s i)
    (ginibreSiteEdgeLabel t j)) = _
  have hLabel (b d : Bool) (p q : J) :
      ginibreSiteEdgeLabel b p=ginibreSiteEdgeLabel d q ↔ b=d ∧ p=q := by
    cases b <;> cases d <;> simp [ginibreSiteEdgeLabel]
  rw [Finset.sum_eq_single i _ (by simp)]
  · change Matrix.single (ginibreSiteEdgeLabel u.rowSite i) (ginibreSiteEdgeLabel u.colSite (i+u.offset))
        (f i c) (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j) =
      (if s=u.rowSite ∧ t=u.colSite ∧ j=i+u.offset then f i c else 0)
    simp only [Matrix.single_apply,hLabel,and_true,eq_comm (a:=u.rowSite),eq_comm (a:=u.colSite),
      eq_comm (a:=i+u.offset)]
  · intro k _ hk
    simp [Matrix.single_apply,hLabel,hk]

theorem norm_crossoverRankOneRegularCoefficientMatrix_entry_le (f : J → Fin 9 → ℂ)
    (i j : J × Bool) :
    let e := crossoverRankOneSpatialEquiv l
    ‖(crossoverRankOneRegularCoefficientMatrix l f).submatrix e e i j‖≤9*‖f i.1‖ := by
  intro e
  change ‖crossoverRankOneRegularCoefficientMatrix l f (ginibreSiteEdgeLabel i.2 i.1)
    (ginibreSiteEdgeLabel j.2 j.1)‖≤_
  rw [crossoverRankOneRegularCoefficientMatrix_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ ↦ ‖f i.1‖) (fun c _ ↦ ?_)).trans_eq ?_)
  · dsimp only
    split_ifs
    · exact norm_le_pi_norm _ _
    · rw [norm_zero]
      exact norm_nonneg _
  · simp [nsmul_eq_mul]

theorem crossoverRankOneRegularCoefficientMatrix_banded (f : J → Fin 9 → ℂ) :
    let e := crossoverRankOneSpatialEquiv l
    ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1
      ((crossoverRankOneRegularCoefficientMatrix l f).submatrix e e) := by
  intro e i j h
  change crossoverRankOneRegularCoefficientMatrix l f (ginibreSiteEdgeLabel i.2 i.1)
    (ginibreSiteEdgeLabel j.2 j.1)=0
  rw [crossoverRankOneRegularCoefficientMatrix_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  dsimp only
  have ho := ginibreRingScalarDeterminantTerms_offset (l:=l) (k:=1) 0 (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ ginibreSpecialFlatBlocks 1)
    (fun _ ↦ ginibreSpecialFlatBlocks 1) c
  have hNe : j.1≠i.1+(crossoverRankOneRegularTermTemplate l c).offset := by
    intro heq
    apply not_le_of_gt h
    change cyclicBlockDistance i.1 j.1≤1
    rw [heq]
    exact cyclicBlockDistance_add_le_one ho i.1
  simp [hNe]

end NHBandPoisson
