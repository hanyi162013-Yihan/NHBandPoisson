module

public import NHBandPoisson.KernelFixedTableWeights

/-! Encode each path-bond endpoint choice by a two-state sign. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def kernelPathSignEquiv (n : ℕ) : (Fin n → Fin 2) ≃ OpenPathEdgeAssignment n :=
  (Equiv.piCongrRight fun _ ↦
    { toFun := fun i ↦ decide (i = (0 : Fin 2))
      invFun := fun b ↦ if b then 0 else 1
      left_inv := by intro i; fin_cases i <;> decide
      right_inv := by intro b; cases b <;> decide }).trans (openPathEdgeAssignmentBoolEquiv n)

theorem kernelPathSignEquiv_apply_val (s : Fin n → Fin 2) (e : Fin n) :
    (kernelPathSignEquiv n s).val e = if s e=0 then e.castSucc else e.succ := by
  dsimp [kernelPathSignEquiv, openPathEdgeAssignmentBoolEquiv]
  split <;> simp_all

theorem zero_mem_kernelOrientationSlots_iff (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    0 ∈ kernelOrientationSlots κ b ↔ ∃ e : Fin n, κ.val e=b ∧ e.succ=b := by
  simp only [kernelOrientationSlots,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨e,h,s⟩
    refine ⟨e,h,?_⟩
    by_cases hb : b=e.succ
    · exact hb.symm
    · simp [pathBondOutwardSlot,hb] at s
  · rintro ⟨e,h,rfl⟩
    exact ⟨e,h,by simp [pathBondOutwardSlot]⟩

theorem two_mem_kernelOrientationSlots_iff (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    2 ∈ kernelOrientationSlots κ b ↔ ∃ e : Fin n, κ.val e=b ∧ e.castSucc=b := by
  simp only [kernelOrientationSlots,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨e,h,s⟩
    refine ⟨e,h,?_⟩
    rcases κ.property e with hc | hs
    · exact hc.symm.trans h
    · have he : b=e.succ := h.symm.trans hs
      simp [pathBondOutwardSlot,he] at s
  · rintro ⟨e,h,rfl⟩
    exact ⟨e,h,by simp [pathBondOutwardSlot,pathBond_castSucc_ne_succ]⟩

theorem zero_mem_kernelPathSignSlots_iff (s : Fin n → Fin 2) (e : Fin n) :
    0 ∈ kernelOrientationSlots (kernelPathSignEquiv n s) e.succ ↔ s e ≠ 0 := by
  rw [zero_mem_kernelOrientationSlots_iff]
  constructor
  · rintro ⟨f,h,hf⟩
    have : f=e := Fin.succ_injective n hf
    rw [this,kernelPathSignEquiv_apply_val] at h
    intro hs
    rw [ite_eq_left hs] at h
    exact pathBond_castSucc_ne_succ e h
  · exact fun h ↦ ⟨e, by rw [kernelPathSignEquiv_apply_val,ite_eq_right h],rfl⟩

theorem two_mem_kernelPathSignSlots_iff (s : Fin n → Fin 2) (e : Fin n) :
    2 ∈ kernelOrientationSlots (kernelPathSignEquiv n s) e.castSucc ↔ s e = 0 := by
  rw [two_mem_kernelOrientationSlots_iff]
  constructor
  · rintro ⟨f,h,hf⟩
    have : f=e := Fin.castSucc_injective n hf
    rw [this,kernelPathSignEquiv_apply_val] at h
    by_contra hs
    rw [ite_eq_right hs] at h
    exact pathBond_castSucc_ne_succ e h.symm
  · exact fun h ↦ ⟨e, by rw [kernelPathSignEquiv_apply_val,ite_eq_left h],rfl⟩

theorem zero_notMem_kernelOrientationSlots_start (κ : OpenPathEdgeAssignment (n+1)) :
    0 ∉ kernelOrientationSlots κ 0 := by
  rw [zero_mem_kernelOrientationSlots_iff]
  rintro ⟨e,_,he⟩
  exact Fin.succ_ne_zero e he

theorem two_notMem_kernelOrientationSlots_end (κ : OpenPathEdgeAssignment n) :
    2 ∉ kernelOrientationSlots κ (Fin.last n) := by
  rw [two_mem_kernelOrientationSlots_iff]
  rintro ⟨e,_,he⟩
  exact pathBond_castSucc_ne_last e he

/-- An inadmissible orientation already has a zero marked-cell factor. -/
theorem kernelNormalizedMarkProduct_eq_zero_of_incompatible (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) (h : ¬ ∀ i j, pathMarkedCells κ i j ≤ B i j) :
    kernelNormalizedMarkProduct W κ B = 0 := by
  push Not at h
  obtain ⟨i,j,hj⟩ := h
  revert hj
  refine Fin.lastCases ?_ (fun e ↦ ?_) j
  · rw [pathMarkedCells_at_last]
    omega
  · rw [pathMarkedCells_at_castSucc]
    by_cases he : κ.val e=i
    · rw [ite_eq_left he]
      intro hB
      have hB' : B i e.castSucc=0 := by omega
      unfold kernelNormalizedMarkProduct
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he,hB']
    · rw [ite_eq_right he]
      omega

theorem kernelReferenceSignSum_eq_unrestricted (a d : Fin W) (z : ℂ) (y : Fin n → ℝ)
    (x : KernelFullTable n) :
    kernelReferenceSignSum a d z y x = kernelForcedEndpointFactor a d x.1 *
      ∑ κ : OpenPathEdgeAssignment n, kernelNormalizedMarkProduct W κ x.2 *
        kernelReferenceLocalProduct a d z (kernelFullRowCapacity W x.1) y κ := by
  unfold kernelReferenceSignSum
  congr 1
  apply Finset.sum_congr rfl
  intro κ _
  split_ifs with h
  · rfl
  · rw [kernelNormalizedMarkProduct_eq_zero_of_incompatible κ _ h,zero_mul]

end NHBandPoisson
