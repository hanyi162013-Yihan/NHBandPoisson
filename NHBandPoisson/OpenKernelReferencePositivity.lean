module

public import NHBandPoisson.OpenKernelReferenceBranch

/-! Positivity and terminal-row symmetry of the exact reference prefactor. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem kernelReferenceConstant_pos (hW : 0 < W) (n : ℕ) (q : ℝ) :
    0 < kernelReferenceConstant W n q := by
  unfold kernelReferenceConstant
  positivity

theorem kernelReferenceTableProduct_nonneg {t : ℝ} (ht : 0 ≤ t)
    (l A : Fin (n+1) → ℕ) (B : Fin (n+1) → Fin (n+1) → ℕ) :
    0 ≤ kernelReferenceTableProduct t l A B := by
  unfold kernelReferenceTableProduct
  apply Finset.prod_nonneg
  intro b _
  unfold kernelPoissonWeight kernelMultinomialWeight
  positivity

theorem kernelNormalizedMarkProduct_nonneg (W : ℕ) (κ : OpenPathEdgeAssignment n)
    (B : Fin (n+1) → Fin (n+1) → ℕ) : 0 ≤ kernelNormalizedMarkProduct W κ B := by
  unfold kernelNormalizedMarkProduct
  positivity

theorem kernelForcedEndpointFactor_nonneg (a d : Fin W) (l : Fin (n+1) → ℕ) :
    0 ≤ kernelForcedEndpointFactor a d l := by
  unfold kernelForcedEndpointFactor
  split <;> positivity

theorem kernelReferenceProfileSum_nonneg (a d : Fin W) (z : ℂ) (y : Fin n → ℝ)
    (l : Fin (n+1) → ℕ) : 0 ≤ kernelReferenceProfileSum a d z y l := by
  unfold kernelReferenceProfileSum
  apply mul_nonneg (kernelForcedEndpointFactor_nonneg a d l)
  apply Finset.sum_nonneg
  intro κ _
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (kernelReferenceTableProduct_nonneg (by positivity) _ _ _)
    (kernelNormalizedMarkProduct_nonneg W κ B)) (kernelReferenceLocalProduct_pos a d z _ y κ).le

theorem kernelReferenceBranchSum_nonneg (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) :
    0 ≤ kernelReferenceBranchSum a d z y :=
  Finset.sum_nonneg fun l _ ↦ kernelReferenceProfileSum_nonneg a d z y l

theorem kernelReferenceBranchSum_eq_of_transverse (a d e : Fin W) (z : ℂ) (y : Fin n → ℝ)
    (hd : a≠d) (he : a≠e) : kernelReferenceBranchSum a d z y = kernelReferenceBranchSum a e z y := by
  simp [kernelReferenceBranchSum,kernelReferenceProfileSum,kernelForcedEndpointFactor,
    kernelReferenceLocalProduct,kernelReferenceBeta,hd,he]

/-- A single feasible zero-forcing diagonal table gives strictly positive
weight in every branch and at every log-mass profile. -/
theorem kernelReferenceBranchSum_pos (hW : 2 ≤ W) (a d : Fin W) (z : ℂ) (y : Fin n → ℝ) :
    0 < kernelReferenceBranchSum a d z y := by
  let l : Fin (n+1) → ℕ := fun _ ↦ 0
  let A := kernelFullRowCapacity W l
  let κ : OpenPathEdgeAssignment n := ⟨Fin.castSucc,fun _ ↦ .inl rfl⟩
  let B (i j : Fin (n+1)) : ℕ := if i=j then A i else 0
  have hL : l ∈ kernelAllForcedProfiles W n := (mem_kernelAllForcedProfiles (by omega) l).mpr (fun _ ↦ Nat.zero_le _)
  have hB : B ∈ kernelMarkedFullTables W l κ := by
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_canonicalSupportedTables A A OpenAdjacent B).mpr
      constructor
      · intro i
        simp [B,Finset.sum_ite_eq]
      constructor
      · intro j
        simp [B,Finset.sum_ite_eq']
      · intro i j h
        have hh : i≠j := fun e ↦ h (.inl e)
        simp [B,hh]
    · intro i j
      refine Fin.lastCases ?_ (fun e ↦ ?_) j
      · simp [pathMarkedCells_at_last]
      · rw [pathMarkedCells_at_castSucc]
        change (if e.castSucc=i then (1 : ℕ) else 0) ≤ if i=e.castSucc then A i else 0
        by_cases h : i=e.castSucc
        · subst i
          simp [A,kernelFullRowCapacity,pathBond_castSucc_ne_last e,l]
          omega
        · simp [h,Ne.symm h]
  have hη : 0 < kernelForcedEndpointFactor a d l := by
    unfold kernelForcedEndpointFactor
    split
    · norm_num
    · have h : 0 < W-1 := by omega
      simp [l,show (((W-1 : ℕ) : ℝ) ≠ 0) by exact_mod_cast h.ne']
  have hPi : 0 < kernelReferenceTableProduct ((W : ℝ)*‖z‖^2) l A B := by
    unfold kernelReferenceTableProduct
    apply Finset.prod_pos
    intro b _
    unfold kernelPoissonWeight kernelMultinomialWeight
    dsimp only [l]
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    positivity
  have hMark : 0 < kernelNormalizedMarkProduct W κ B := by
    unfold kernelNormalizedMarkProduct
    apply Finset.prod_pos
    intro e _
    change 0 < (B e.castSucc e.castSucc : ℝ) / W
    have hx : B e.castSucc e.castSucc = W := by
      simp [B,A,kernelFullRowCapacity,pathBond_castSucc_ne_last e,l]
    rw [hx]
    positivity
  let G (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ) : ℝ :=
    kernelReferenceTableProduct ((W : ℝ)*‖z‖^2) l A B * kernelNormalizedMarkProduct W κ B *
      kernelReferenceLocalProduct a d z A y κ
  have hG (κ : OpenPathEdgeAssignment n) (B : Fin (n+1) → Fin (n+1) → ℕ) : 0 ≤ G κ B :=
    mul_nonneg (mul_nonneg (kernelReferenceTableProduct_nonneg (by positivity) l A B)
      (kernelNormalizedMarkProduct_nonneg W κ B)) (kernelReferenceLocalProduct_pos a d z A y κ).le
  have hGpos : 0 < G κ B := mul_pos (mul_pos hPi hMark) (kernelReferenceLocalProduct_pos a d z A y κ)
  let J (κ : OpenPathEdgeAssignment n) := ∑ B ∈ kernelMarkedFullTables W l κ, G κ B
  have hJ : G κ B ≤ J κ := Finset.single_le_sum (f := G κ) (fun B _ ↦ hG κ B) hB
  have hAll : J κ ≤ ∑ κ : OpenPathEdgeAssignment n, J κ :=
    Finset.single_le_sum (f := J) (fun κ _ ↦ Finset.sum_nonneg fun B _ ↦ hG κ B) (Finset.mem_univ κ)
  have hp : 0 < kernelReferenceProfileSum a d z y l :=
    mul_pos hη ((hGpos.trans_le hJ).trans_le hAll)
  exact hp.trans_le (Finset.single_le_sum (fun l _ ↦ kernelReferenceProfileSum_nonneg a d z y l) hL)

end NHBandPoisson
