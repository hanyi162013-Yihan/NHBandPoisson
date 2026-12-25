module

public import NHBandPoisson.BoxSpectralMinors
public import NHBandPoisson.CyclicWitness
public import NHBandPoisson.OpenGapSupport
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! A scalar tridiagonal witness for disjoint full and principal-minor
spectra in an open band. The cut at the deleted site separates two
halves whose diagonal shifts keep their possible eigenvalues disjoint. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

private def pathWitness (e : I ≃ Fin n) (a : I) : Matrix I I ℂ :=
  Matrix.diagonal (fun i ↦ if (e a).val<(e i).val then (5:ℂ) else 0) +
    Matrix.of (fun i j ↦ if (e j).val+1=(e i).val ∨ (e i).val+1=(e j).val then (1:ℂ) else 0)

omit [Fintype I] in
private theorem pathWitness_isSymm (e : I ≃ Fin n) (a : I) : (pathWitness e a).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  unfold pathWitness
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h,or_comm]

private def atRank (e : I ≃ Fin n) (v : I → ℂ) (k : ℕ) : ℂ :=
  if hk : k<n then v (e.symm ⟨k,hk⟩) else 0

omit [Fintype I] [DecidableEq I] in
private theorem atRank_val (e : I ≃ Fin n) (v : I → ℂ) (i : I) :
    atRank e v (e i).val=v i := by
  unfold atRank
  rw [dite_eq_left (e i).isLt]
  exact congrArg v (e.symm_apply_apply i)

private theorem pathWitness_mulVec_apply (e : I ≃ Fin n) (a : I)
    (v : I → ℂ) (i : I) :
    (pathWitness e a *ᵥ v) i =
      (if (e a).val<(e i).val then 5 else 0)*v i +
        ((if (e i).val=0 then 0 else atRank e v ((e i).val-1))+atRank e v ((e i).val+1)) := by
  rw [pathWitness,Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  have hSplit (j : I) :
      (if (e j).val+1=(e i).val ∨ (e i).val+1=(e j).val then v j else 0) =
        (if (e j).val+1=(e i).val then v j else 0)+
        (if (e i).val+1=(e j).val then v j else 0) := by
    by_cases h₁ : (e j).val+1=(e i).val
    · have h₂ : ¬(e i).val+1=(e j).val := by omega
      simp [h₁,h₂]
    · simp [h₁]
  simp only [hSplit,Finset.sum_add_distrib]
  congr 1
  · by_cases h : (e i).val=0
    · rw [ite_eq_left h]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    · let k : Fin n := ⟨(e i).val-1,by have := (e i).isLt; omega⟩
      let j := e.symm k
      have hj : (e j).val+1=(e i).val := by
        change (e (e.symm k)).val+1=_
        rw [e.apply_symm_apply]
        change (e i).val-1+1=_
        omega
      rw [Finset.sum_eq_single j,ite_eq_left hj,ite_eq_right h,atRank,dite_eq_left k.isLt]
      · intro u _ hu
        refine ite_eq_right ?_
        intro hv
        apply hu
        exact e.injective (Fin.ext (by omega))
      · simp
  · by_cases h : (e i).val+1<n
    · let j := e.symm ⟨(e i).val+1,h⟩
      have hj : (e i).val+1=(e j).val := by simp [j]
      rw [Finset.sum_eq_single j,ite_eq_left hj,atRank,dite_eq_left h]
      · intro u _ hu
        refine ite_eq_right ?_
        intro hv
        apply hu
        exact e.injective (Fin.ext (hv.symm.trans hj))
      · simp
    · rw [atRank,dite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      have hj := (e j).isLt
      exact ite_eq_right (by omega)

private theorem pathWitness_eigenvector_row (e : I ≃ Fin n) (a : I) (v : I → ℂ)
    {z : ℂ} (hv : pathWitness e a *ᵥ v=z • v) (i : I) :
    (z-(if (e a).val<(e i).val then 5 else 0))*v i =
      (if (e i).val=0 then 0 else atRank e v ((e i).val-1))+atRank e v ((e i).val+1) := by
  have h := congrFun hv i
  rw [pathWitness_mulVec_apply] at h
  change _ = z*v i at h
  rw [sub_mul,← h]
  ring

private theorem norm_pathWitness_eigenvector_le_two (e : I ≃ Fin n) (a : I) (v : I → ℂ)
    {z : ℂ} (hv : pathWitness e a *ᵥ v=z • v) (i : I) (hi : v i≠0)
    (hPrev : (e i).val≠0 → ‖atRank e v ((e i).val-1)‖≤‖v i‖)
    (hNext : ‖atRank e v ((e i).val+1)‖≤‖v i‖) :
    ‖z-(if (e a).val<(e i).val then (5:ℂ) else 0)‖≤2 := by
  have h := congrArg norm (pathWitness_eigenvector_row e a v hv i)
  rw [norm_mul] at h
  have hPrev' : ‖(if (e i).val=0 then 0 else atRank e v ((e i).val-1))‖≤‖v i‖ := by
    by_cases h₀ : (e i).val=0
    · simpa only [ite_eq_left h₀,norm_zero] using norm_nonneg (v i)
    · simpa only [ite_eq_right h₀] using hPrev h₀
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hi)).mp
  rw [h,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hPrev' hNext)

private theorem norm_pathWitness_eigenvector_side_le_two (e : I ≃ Fin n) (a : I) (v : I → ℂ)
    {z d : ℂ} (hv : pathWitness e a *ᵥ v=z • v) (S : Finset I)
    (hDiag : ∀ i∈S, (if (e a).val<(e i).val then (5:ℂ) else 0)=d)
    (hSide : ∀ i∈S, ∀ j : I, (e j).val+1=(e i).val ∨ (e i).val+1=(e j).val → j∈S ∨ v j=0)
    (hS : ∃ j∈S, v j≠0) :
    ‖z-d‖≤2 := by
  obtain ⟨j,hj,hjv⟩ := hS
  obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image S (fun k ↦ ‖v k‖) ⟨j,hj⟩
  have hvi : v i≠0 := norm_pos_iff.mp ((norm_pos_iff.mpr hjv).trans_le (hMax j hj))
  have hNeighbor (k : ℕ) (hk' : k+1=(e i).val ∨ (e i).val+1=k) :
      ‖atRank e v k‖≤‖v i‖ := by
    by_cases hk : k<n
    · let u := e.symm (⟨k,hk⟩ : Fin n)
      have hu : (e u).val=k := by simp [u]
      rw [atRank,dite_eq_left hk]
      change ‖v u‖≤‖v i‖
      obtain huS | hu0 := hSide i hi u (by simpa only [hu] using hk')
      · exact hMax u huS
      · simp [hu0]
    · rw [atRank,dite_eq_right hk,norm_zero]
      exact norm_nonneg _
  have h := norm_pathWitness_eigenvector_le_two e a v hv i hvi
    (fun hi₀ ↦ hNeighbor _ (Or.inl (by omega))) (hNeighbor _ (Or.inr rfl))
  rwa [hDiag i hi] at h

private theorem pathWitness_has_zero_side (e : I ≃ Fin n) (a : I) (v : I → ℂ)
    {z : ℂ} (hv : pathWitness e a *ᵥ v=z • v) (ha : v a=0) :
    (∀ j, (e j).val≤(e a).val → v j=0) ∨ (∀ j, (e a).val≤(e j).val → v j=0) := by
  classical
  by_contra! h
  obtain ⟨⟨j,hj,hjv⟩,⟨k,hk,hkv⟩⟩ := h
  let S := Finset.univ.filter (fun i : I ↦ (e i).val<(e a).val)
  let T := Finset.univ.filter (fun i : I ↦ (e a).val<(e i).val)
  have hJ : (e j).val<(e a).val := by
    refine lt_of_le_of_ne hj ?_
    intro he
    exact hjv ((e.injective (Fin.ext he)).symm ▸ ha)
  have hK : (e a).val<(e k).val := by
    refine lt_of_le_of_ne hk ?_
    intro he
    exact hkv (e.injective (Fin.ext he) ▸ ha)
  have hS : ∀ i∈S, (e i).val<(e a).val := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hT : ∀ i∈T, (e a).val<(e i).val := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hLeft : ‖z-(0:ℂ)‖≤2 := by
    refine norm_pathWitness_eigenvector_side_le_two e a v hv S
      (fun i hi ↦ ite_eq_right (not_lt.mpr (hS i hi).le)) ?_
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩,hjv⟩
    intro i hi u hu
    by_cases h : (e u).val<(e a).val
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · have he : (e u).val=(e a).val := by have := hS i hi; omega
      exact Or.inr ((e.injective (Fin.ext he)).symm ▸ ha)
  have hRight : ‖z-(5:ℂ)‖≤2 := by
    refine norm_pathWitness_eigenvector_side_le_two e a v hv T
      (fun i hi ↦ ite_eq_left (hT i hi)) ?_
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hK⟩,hkv⟩
    intro i hi u hu
    by_cases h : (e a).val<(e u).val
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · have he : (e u).val=(e a).val := by have := hT i hi; omega
      exact Or.inr ((e.injective (Fin.ext he)).symm ▸ ha)
  have hFive : ‖(5:ℂ)‖≤4 := by
    calc
      _ = ‖z-(z-5)‖ := by congr 1; ring
      _ ≤ ‖z‖+‖z-5‖ := norm_sub_le _ _
      _ ≤ 4 := by rw [sub_zero] at hLeft; linarith
  norm_num at hFive

private theorem pathWitness_eigenvector_eq_zero (e : I ≃ Fin n) (a : I) (v : I → ℂ)
    {z : ℂ} (hv : pathWitness e a *ᵥ v=z • v) (ha : v a=0) :
    v=0 := by
  classical
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  change v j≠0 at hj
  let S := Finset.univ.filter (fun i : I ↦ v i≠0)
  have hS : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hNe (u : I) (hu : u∈S) : v u≠0 := (Finset.mem_filter.mp hu).2
  have hZero (u : I) (hu : u∉S) : v u=0 := by simpa [S] using hu
  obtain hLeft | hRight := pathWitness_has_zero_side e a v hv ha
  · obtain ⟨i,hi,hMin⟩ := Finset.exists_min_image S (fun k ↦ (e k).val) hS
    have hai : (e a).val<(e i).val := lt_of_not_ge (fun h ↦ hNe i hi (hLeft i h))
    let k : Fin n := ⟨(e i).val-1,by have := (e i).isLt; omega⟩
    let u := e.symm k
    have hu : (e u).val+1=(e i).val := by
      change (e (e.symm k)).val+1=_
      rw [e.apply_symm_apply]
      change (e i).val-1+1=_
      omega
    have huv : v u=0 := hZero u (fun h ↦ by have := hMin u h; omega)
    have hPrev : (if (e u).val=0 then 0 else atRank e v ((e u).val-1))=0 := by
      by_cases h₀ : (e u).val=0
      · rw [ite_eq_left h₀]
      · have hr : (e u).val-1<n := (Nat.sub_le ..).trans_lt (e u).isLt
        rw [ite_eq_right h₀,atRank,dite_eq_left hr]
        apply hZero
        intro h
        have hm := hMin _ h
        rw [e.apply_symm_apply] at hm
        change (e i).val≤(e u).val-1 at hm
        omega
    have he := pathWitness_eigenvector_row e a v hv u
    rw [huv,mul_zero,hPrev,zero_add,hu,atRank_val] at he
    exact hNe i hi he.symm
  · obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image S (fun k ↦ (e k).val) hS
    have hia : (e i).val<(e a).val := lt_of_not_ge (fun h ↦ hNe i hi (hRight i h))
    let k : Fin n := ⟨(e i).val+1,by have := (e a).isLt; omega⟩
    let u := e.symm k
    have hu : (e u).val=(e i).val+1 := by simp [u,k]
    have huv : v u=0 := hZero u (fun h ↦ by have := hMax u h; omega)
    have hNext : atRank e v ((e u).val+1)=0 := by
      by_cases h₀ : (e u).val+1<n
      · rw [atRank,dite_eq_left h₀]
        apply hZero
        intro h
        have hm := hMax _ h
        rw [e.apply_symm_apply] at hm
        change (e u).val+1≤(e i).val at hm
        omega
      · exact dite_eq_right h₀
    have he := pathWitness_eigenvector_row e a v hv u
    rw [huv,mul_zero,ite_eq_right (by omega),hNext,add_zero,hu,Nat.add_sub_cancel,atRank_val] at he
    exact hNe i hi he.symm

variable {W ℓ : ℕ}

private theorem openAdjacent_of_scalar_successor (i j : Site W ℓ)
    (h : (finProdFinEquiv i).val+1=(finProdFinEquiv j).val) : OpenAdjacent i.1 j.1 := by
  let e : Site W ℓ ≃ Fin (ℓ*W) := finProdFinEquiv
  have hW : 0<W := i.2.pos
  have hBlock (u : Site W ℓ) : (e u).val/W=u.1.val := by
    change (u.2.val+W*u.1.val)/W=u.1.val
    rw [Nat.add_mul_div_left _ _ hW,Nat.div_eq_of_lt u.2.isLt,zero_add]
  have hLo : i.1.val≤j.1.val := by
    rw [← hBlock i,← hBlock j]
    apply Nat.div_le_div_right
    change (e i).val+1=(e j).val at h
    omega
  have hHi : j.1.val ≤ i.1.val+1 := by
    rw [← hBlock i,← hBlock j]
    change (e i).val+1=(e j).val at h
    rw [← h]
    calc
      _ ≤ ((e i).val+W)/W := Nat.div_le_div_right (by omega)
      _ = _ := Nat.add_div_right _ hW
  by_cases he : i.1.val=j.1.val
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Or.inl (by omega))

private theorem openPathWitness_realizable (a : Site W ℓ) :
    ∃ x : OpenDirectedEntry W ℓ → ℂ, assembleOpen x = pathWitness finProdFinEquiv a := by
  let A := pathWitness finProdFinEquiv a
  refine ⟨fun p ↦ A p.val.1 p.val.2, ?_⟩
  ext i j
  by_cases h : OpenAdjacent i.1 j.1
  · simp [assembleOpen,h,A]
  · have hne : i≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
    have h₁ : ¬(finProdFinEquiv j).val+1=(finProdFinEquiv i).val :=
      fun he ↦ h (openAdjacent_comm.mp (openAdjacent_of_scalar_successor j i he))
    have h₂ : ¬(finProdFinEquiv i).val+1=(finProdFinEquiv j).val :=
      fun he ↦ h (openAdjacent_of_scalar_successor i j he)
    rw [assembleOpen,dite_eq_right h,pathWitness,Matrix.add_apply,Matrix.diagonal_apply_ne _ hne,
      Matrix.of_apply,ite_eq_right (not_or.mpr ⟨h₁,h₂⟩),add_zero]

private theorem openPathWitness_charpoly_coprime (a : Site W ℓ) :
    let A := pathWitness finProdFinEquiv a
    IsCoprime A.charpoly (principalMinor A a).charpoly := by
  let e : Site W ℓ ≃ Fin (ℓ*W) := finProdFinEquiv
  let A := pathWitness e a
  change IsCoprime A.charpoly (principalMinor A a).charpoly
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro z
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hA : A.charpoly.IsRoot z
  · apply Or.inr
    intro hB
    have hv' := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin z).2
      (by simpa only [Matrix.charpoly_mulVecLin] using hA)
    have hw' := (Module.End.hasEigenvalue_iff_isRoot_charpoly (principalMinor A a).mulVecLin z).2
      (by simpa only [Matrix.charpoly_mulVecLin] using Polynomial.IsRoot.def.mpr hB)
    obtain ⟨v,hv⟩ := hv'.exists_hasEigenvector
    obtain ⟨u,hu⟩ := hw'.exists_hasEigenvector
    let w := extendAtZero a u
    let M := A-z • 1
    have hvM : M *ᵥ v=0 := by
      have he : A *ᵥ v=z • v := hv.apply_eq_smul
      simp only [M,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,sub_self]
    have hwRow (j : Site W ℓ) (hj : j≠a) : (M *ᵥ w) j=0 := by
      let k : DeletedSite a := ⟨j,hj⟩
      have he : (principalMinor A a *ᵥ u) k = z*u k := congrFun hu.apply_eq_smul k
      rw [principalMinor_mulVec] at he
      change (A *ᵥ w) j=z*u k at he
      simp only [M,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,he,show w j=u k from extendAtZero_at_retained a u k,sub_self]
    let t := (M *ᵥ w) a
    have hwM : M *ᵥ w=Pi.single a t := by
      funext j
      by_cases hj : j=a
      · subst j; simp [t]
      · rw [Pi.single_eq_of_ne hj,hwRow j hj]
    by_cases ht : t=0
    · have h0 : M *ᵥ w=0 := by rw [hwM,ht,Pi.single_zero]
      have hwA : A *ᵥ w=z • w := sub_eq_zero.mp (by
        simpa only [M,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] using h0)
      have hz := pathWitness_eigenvector_eq_zero e a w hwA (extendAtZero_at_removed a u)
      apply hu.2
      funext j
      have hj := congrFun hz j.val
      simpa only [w,extendAtZero_at_retained,Pi.zero_apply] using hj
    · have hsM : M.IsSymm := (pathWitness_isSymm e a).sub (Matrix.isSymm_one.smul z)
      have h := hsM.dotProduct_mulVec_comm (x := v) (y := w)
      rw [hvM,hwM,dotProduct_zero,dotProduct_single] at h
      have hva : v a=0 := (mul_eq_zero.mp h).resolve_right ht
      exact hv.2 (pathWitness_eigenvector_eq_zero e a v hv.apply_eq_smul hva)
  · exact Or.inl (fun h ↦ hA (Polynomial.IsRoot.def.mpr h))

theorem exists_openBox_charpoly_coprime_principalMinor (a : Site W ℓ) :
    ∃ x : OpenDirectedEntry W ℓ → ℂ, IsCoprime (assembleOpen x).charpoly (principalMinor (assembleOpen x) a).charpoly := by
  obtain ⟨x,hx⟩ := openPathWitness_realizable a
  exact ⟨x,hx.symm ▸ openPathWitness_charpoly_coprime a⟩

end NHBandPoisson
