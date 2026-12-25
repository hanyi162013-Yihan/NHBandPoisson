module

public import NHBandPoisson.PeriodicPartitionCutEdges
public import NHBandPoisson.OpenResolventFractionalDisk
public import NHBandPoisson.BoxResolventTranspose

/-! Restricting an eigenvector to one cut path produces a residual
controlled by the original entries next to the cuts. -/

@[expose] public section

noncomputable section

open Metric Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem norm_mulVec_le_of_entry_bounds {I : Type*} [Fintype I]
    (A : Matrix I I ℂ) (v : I→ℂ) {T t : ℝ}
    (hA : ∀ x y,‖A x y‖≤T) (hv : ∀ y,‖v y‖≤t) (x : I) :
    ‖(A *ᵥ v) x‖≤(Fintype.card I:ℝ)*(T*t) := by
  rw [Matrix.mulVec,dotProduct]
  have hT : 0≤T := (norm_nonneg (A x x)).trans (hA x x)
  calc
    _≤∑ y,‖A x y*v y‖ := norm_sum_le _ _
    _≤∑ _y : I,T*t := Finset.sum_le_sum fun y _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hA x y) (hv y) (norm_nonneg _) hT
    _=_ := by simp [nsmul_eq_mul]

theorem totalMass_le_of_uniform_entry_bound {v : BandVector W L} {t : ℝ}
    (hv : ∀ y,‖v y‖≤t) :
    totalMass v≤((W*L:ℕ):ℝ)*t^2 := by
  rw [totalMass_eq_sum_site]
  calc
    _≤∑ _y : Site W L,t^2 := Finset.sum_le_sum fun y _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hv y) 2
    _=_ := by simp [nsmul_eq_mul,mul_comm (L:ℝ) (W:ℝ)]

namespace OpenPathPartition

def leafRestriction (P : OpenPathPartition L) (i : P.Leaf) (v : BandVector W L) :
    BandVector W (P.leafLength i) :=
  v ∘ P.leafSiteEmbedding W i

theorem totalMass_leafRestriction (P : OpenPathPartition L) (i : P.Leaf) (v : BandVector W L) :
    totalMass (P.leafRestriction i v)=∑ b∈P.leafBlocks i,blockMass v b := by
  classical
  let e : Fin (P.leafLength i) ↪ Fin L :=
    ⟨fun b ↦ ⟨P.leafStart i+b.val,(Nat.add_lt_add_left b.isLt _).trans_le (P.leafStart_add_leafLength_le i)⟩,
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have he : Finset.univ.map e=P.leafBlocks i := by
    ext b
    simp only [leafBlocks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left x.isLt _⟩
    · intro hb
      refine ⟨⟨b.val-P.leafStart i,by omega⟩,Fin.ext ?_⟩
      change P.leafStart i+(b.val-P.leafStart i)=b.val
      omega
  rw [← he,Finset.sum_map,totalMass]
  apply Finset.sum_congr rfl
  intro b _
  rfl

theorem leafMatrix_mulVec_leafRestriction (P : OpenPathPartition L) (A : BandMatrix W L)
    (i : P.Leaf) (v : BandVector W L) (x : Site W (P.leafLength i)) :
    (P.leafMatrix A i *ᵥ P.leafRestriction i v) x=
      (P.decoupledMatrix A *ᵥ v) (P.leafSiteEmbedding W i x) := by
  classical
  let u := P.leafSiteEmbedding W i x
  let f (y : Site W L) := P.decoupledMatrix A u y*v y
  change (∑ y : Site W (P.leafLength i),P.leafMatrix A i x y*P.leafRestriction i v y)=∑ y,f y
  rw [← Equiv.sum_comp (P.leafSiteEquiv W) f,Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro y _
    rw [P.leafSiteEquiv_apply]
    unfold f
    change _=P.decoupledMatrix A (P.leafSiteEmbedding W i x) (P.leafSiteEmbedding W i y)*
      v (P.leafSiteEmbedding W i y)
    rw [P.decoupledMatrix_apply_same_leaf _ (by simp only [P.leafIndex_leafSiteEmbedding])]
    rfl
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro y _
    rw [P.leafSiteEquiv_apply]
    unfold f
    rw [P.decoupledMatrix_apply_distinct_leaf _ (by
      change P.leafIndex (P.leafSiteEmbedding W i x)≠P.leafIndex (P.leafSiteEmbedding W j y)
      simpa only [P.leafIndex_leafSiteEmbedding] using hj.symm),zero_mul]
  · simp

theorem leafMatrix_transpose (P : OpenPathPartition L) (A : BandMatrix W L) (i : P.Leaf) :
    P.leafMatrix Aᵀ i=(P.leafMatrix A i)ᵀ := rfl

theorem cutPeriodicWrap_transpose (A : BandMatrix W L) :
    cutPeriodicWrap Aᵀ=(cutPeriodicWrap A)ᵀ := by
  ext x y
  simp only [cutPeriodicWrap,Matrix.transpose_apply,openAdjacent_comm (i:=x.1) (j:=y.1)]

theorem leafResidual_bound_of_rightEigenpair [NeZero L] (P : OpenPathPartition L)
    (A : BandMatrix W L) (z : ℂ) (v : BandVector W L) (i : P.Leaf)
    (hBand : ∀ x y : Site W L,¬Adjacent x.1 y.1 → A x y=0)
    (hEigen : RightEigenpair A z v) {T t : ℝ} (hT : 0≤T) (ht : 0≤t)
    (hA : ∀ x y,‖A x y‖≤T)
    (hv : ∀ y : Site W L,y.1∈cyclicEdgeCollar P.periodicCutEdges 1 → ‖v y‖≤t)
    (x : Site W (P.leafLength i)) :
    ‖(shiftedBandMatrix (P.leafMatrix (cutPeriodicWrap A) i) z *ᵥ P.leafRestriction i v) x‖≤
      ((W*L:ℕ):ℝ)*(T*t) := by
  let D := P.decoupledMatrix (cutPeriodicWrap A)
  let u := P.leafSiteEmbedding W i x
  have hEq :
      (shiftedBandMatrix (P.leafMatrix (cutPeriodicWrap A) i) z *ᵥ P.leafRestriction i v) x=
        ((D-A) *ᵥ v) u := by
    simp only [shiftedBandMatrix,Matrix.sub_mulVec,Pi.sub_apply,Matrix.smul_mulVec,Matrix.one_mulVec,
      leafMatrix_mulVec_leafRestriction]
    rw [show A *ᵥ v=z • v from hEigen]
    rfl
  rw [hEq,Matrix.mulVec,dotProduct]
  calc
    _≤∑ y,‖(D-A) u y*v y‖ := norm_sum_le _ _
    _≤∑ _y : Site W L,T*t := Finset.sum_le_sum fun y _ ↦ by
      rcases P.decoupledRing_entry_eq_or_zero A u y with hSame | hZero
      · simp only [Matrix.sub_apply,show D u y=A u y from hSame,sub_self,zero_mul,norm_zero]
        exact mul_nonneg hT ht
      · by_cases hA₀ : A u y=0
        · simp only [Matrix.sub_apply,show D u y=0 from hZero,hA₀,sub_zero,zero_mul,norm_zero]
          exact mul_nonneg hT ht
        · have hNe : P.decoupledMatrix (cutPeriodicWrap A) u y≠A u y := by
            rw [hZero]; exact Ne.symm hA₀
          have hy := (P.mem_cyclicEdgeCollar_of_decoupledRing_entry_ne A hBand hNe).2
          simp only [Matrix.sub_apply,show D u y=0 from hZero,zero_sub,norm_mul,norm_neg]
          exact mul_le_mul (hA u y) (hv y hy) (norm_nonneg _) hT
    _=_ := by simp [nsmul_eq_mul,mul_comm (L:ℝ) (W:ℝ)]

theorem leafResidual_bound_of_leftEigenpair [NeZero L] (P : OpenPathPartition L)
    (A : BandMatrix W L) (z : ℂ) (v : BandVector W L) (i : P.Leaf)
    (hBand : ∀ x y : Site W L,¬Adjacent x.1 y.1 → A x y=0)
    (hEigen : LeftEigenpair A z v) {T t : ℝ} (hT : 0≤T) (ht : 0≤t)
    (hA : ∀ x y,‖A x y‖≤T)
    (hv : ∀ y : Site W L,y.1∈cyclicEdgeCollar P.periodicCutEdges 1 → ‖v y‖≤t)
    (x : Site W (P.leafLength i)) :
    ‖((star (P.leafRestriction i v)) ᵥ* shiftedBandMatrix (P.leafMatrix (cutPeriodicWrap A) i) z) x‖≤
      ((W*L:ℕ):ℝ)*(T*t) := by
  have hPair : RightEigenpair Aᵀ z (star v) := by
    rw [RightEigenpair,Matrix.mulVec_transpose]
    exact (leftEigenpair_iff_row A z v).mp hEigen
  have h := P.leafResidual_bound_of_rightEigenpair Aᵀ z (star v) i
    (fun x y hy ↦ hBand y x (fun e ↦ hy (adjacent_symm e))) hPair hT ht
    (fun x y ↦ hA y x) (fun y hy ↦ by simpa only [Pi.star_apply,norm_star] using hv y hy) x
  have hStar : P.leafRestriction i (star v)=star (P.leafRestriction i v) := by rfl
  simpa only [cutPeriodicWrap_transpose,leafMatrix_transpose,shiftedBandMatrix_transpose,
    Matrix.mulVec_transpose,hStar] using h

end OpenPathPartition

theorem exists_root_in_closedBall_of_small_residual {p : ℝ} (hp : 0<p)
    (A : BandMatrix W L) {z : ℂ} {r T t : ℝ} (hr : 0<r) (hT : 0≤T)
    {U : Set ℂ} (hU : ball z r⊆U)
    (hArea : openResolventArea p U A≤ENNReal.ofReal ((3*Real.pi*r^2/8)*T^(2*p)))
    {v : BandVector W L}
    (hRes : (∀ x,‖(shiftedBandMatrix A z *ᵥ v) x‖≤t) ∨
      (∀ x,‖(star v ᵥ* shiftedBandMatrix A z) x‖≤t))
    (hMass : ((W*L:ℕ):ℝ)*(((W*L:ℕ):ℝ)*(T*t))^2<totalMass v) :
    ∃ w∈closedBall z r,A.charpoly.IsRoot w := by
  by_contra! hZero
  let M := shiftedBandMatrix A z
  have hDet : M.det≠0 := by
    intro h
    apply hZero z (mem_closedBall_self hr.le)
    exact (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A z).mp (by rw [eval_shiftedDetPolynomial]; exact h)
  have hBound (i j : Site W L) : ‖M⁻¹ i j‖≤T :=
    resolventEntryNorm_le_of_openResolventArea hp A hr hT hZero hU hArea i j
  have hEntry : ∀ x,‖v x‖≤((W*L:ℕ):ℝ)*(T*t) := by
    intro x
    rcases hRes with hRight | hLeft
    · have hInv : M⁻¹ *ᵥ (M *ᵥ v)=v := by
        rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet),Matrix.one_mulVec]
      have h := norm_mulVec_le_of_entry_bounds M⁻¹ (M *ᵥ v) hBound hRight x
      simpa only [hInv,card_site] using h
    · have hInv : (star v ᵥ* M) ᵥ* M⁻¹=star v := by
        rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet),Matrix.vecMul_one]
      have h := norm_mulVec_le_of_entry_bounds (M⁻¹)ᵀ (star v ᵥ* M)
        (fun i j ↦ hBound j i) hLeft x
      simpa only [Matrix.mulVec_transpose,hInv,Pi.star_apply,norm_star,card_site] using h
  exact (not_le_of_gt hMass) (totalMass_le_of_uniform_entry_bound hEntry)

end NHBandPoisson
