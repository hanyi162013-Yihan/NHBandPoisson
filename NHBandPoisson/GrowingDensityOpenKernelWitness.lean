module

public import NHBandPoisson.OpenKernelGenericity

/-! A rooted open-chain witness for a deleted row in an arbitrary block. -/

@[expose] public noncomputable section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private def growingDensityKernelParent (r j : Site W n) : Site W n :=
  if hl : j.1.val < r.1.val then (⟨j.1.val+1, by have := r.1.isLt; omega⟩, r.2)
  else if hr : r.1.val < j.1.val then (⟨j.1.val-1, by have := j.1.isLt; omega⟩, r.2)
  else r

private theorem openAdjacent_growingDensityKernelParent (r j : Site W n) :
    OpenAdjacent j.1 (growingDensityKernelParent r j).1 := by
  unfold growingDensityKernelParent
  split
  · exact Or.inr (Or.inl rfl)
  · rename_i hl
    split
    · rename_i hr
      exact Or.inr (Or.inr (by dsimp; omega))
    · rename_i hr
      exact Or.inl (Fin.ext (by omega))

private def growingDensityKernelDepth (r j : Site W n) : ℕ :=
  max (r.1.val-j.1.val) (j.1.val-r.1.val)

private theorem growingDensityKernelParent_converges (r j : Site W n) :
    growingDensityKernelParent r j = r ∨
      growingDensityKernelDepth r (growingDensityKernelParent r j) < growingDensityKernelDepth r j := by
  unfold growingDensityKernelParent
  split
  · right
    unfold growingDensityKernelDepth
    dsimp
    omega
  · split
    · right
      unfold growingDensityKernelDepth
      dsimp
      omega
    · exact Or.inl rfl

private def growingDensityKernelParentMatrix (r : Site W n) : BandMatrix W n :=
  fun j k ↦ if growingDensityKernelParent r j = k then 1 else 0

private def growingDensityKernelTreeMatrix (r : Site W n) : BandMatrix W n :=
  1-growingDensityKernelParentMatrix r

private theorem growingDensityKernelTreeMatrix_mulVec (r : Site W n) (v : BandVector W n)
    (j : Site W n) : (growingDensityKernelTreeMatrix r *ᵥ v) j =
      v j-v (growingDensityKernelParent r j) := by
  have h : (growingDensityKernelParentMatrix r *ᵥ v) j =
      v (growingDensityKernelParent r j) := by
    simp [growingDensityKernelParentMatrix, Matrix.mulVec, dotProduct, ite_mul]
  rw [growingDensityKernelTreeMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, h]

private theorem growingDensityKernelTreeMatrix_principalMinor_det_ne_zero (r : Site W n) :
    (principalMinor (growingDensityKernelTreeMatrix r) r).det ≠ 0 := by
  let M := growingDensityKernelTreeMatrix r
  have hker (v : DeletedSite r → ℂ) (hv : principalMinor M r *ᵥ v = 0) : v = 0 := by
    let w := extendAtZero r v
    have hRoot : w r = 0 := extendAtZero_at_removed _ _
    have hNext (j : Site W n) (hj : j ≠ r) : w j = w (growingDensityKernelParent r j) := by
      have h := congrFun hv (⟨j,hj⟩ : DeletedSite r)
      rw [principalMinor_mulVec] at h
      change (growingDensityKernelTreeMatrix r *ᵥ w) j = 0 at h
      rw [growingDensityKernelTreeMatrix_mulVec] at h
      exact sub_eq_zero.mp h
    have hZero (d : ℕ) : ∀ j : Site W n, growingDensityKernelDepth r j = d → w j = 0 := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hj
        by_cases h : j = r
        · rw [h]
          exact hRoot
        · rw [hNext j h]
          rcases growingDensityKernelParent_converges r j with he|hd
          · rwa [he]
          · exact ih _ (hd.trans_eq hj) _ rfl
    funext j
    exact (extendAtZero_at_retained r v j).symm.trans (hZero _ j.val rfl)
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  apply sub_eq_zero.mp
  exact hker (v-w) (by rw [Matrix.mulVec_sub, he, sub_self])

theorem exists_growingDensityOpenKernelWitness (r : Site W n) (z : ℂ) :
    ∃ x : OpenDirectedEntry W n → ℂ,
      (principalMinor (shiftedBandMatrix (assembleOpen x) z) r).det ≠ 0 ∧
      pinnedRowCandidate (assembleOpen x) z r = fun _ ↦ 1 := by
  let M := growingDensityKernelTreeMatrix r
  let A : BandMatrix W n := z • 1+M
  let x (p : OpenDirectedEntry W n) := A p.val.1 p.val.2
  have hx : assembleOpen x = A := by
    ext j k
    by_cases h : OpenAdjacent j.1 k.1
    · simp [assembleOpen, h, x]
    · have hs : j ≠ k := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      have hp : growingDensityKernelParent r j ≠ k := fun he ↦
        h ((congrArg Prod.fst he) ▸ openAdjacent_growingDensityKernelParent r j)
      simp [assembleOpen, h, A, M, growingDensityKernelTreeMatrix, growingDensityKernelParentMatrix, hs, hp]
  have hM : shiftedBandMatrix A z = M := by
    change z • 1+M-z • 1=M
    abel
  have hDet : (principalMinor (shiftedBandMatrix A z) r).det ≠ 0 := by
    rw [hM]
    exact growingDensityKernelTreeMatrix_principalMinor_det_ne_zero r
  refine ⟨x, hx.symm ▸ hDet, ?_⟩
  rw [hx]
  symm
  apply eq_pinnedRowCandidate_of_retainedEquations A z r hDet (fun _ ↦ 1) rfl
  intro j _
  rw [hM, show M = growingDensityKernelTreeMatrix r from rfl, growingDensityKernelTreeMatrix_mulVec, sub_self]

end NHBandPoisson
