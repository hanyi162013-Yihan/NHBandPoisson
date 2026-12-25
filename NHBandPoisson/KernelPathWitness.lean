module

public import NHBandPoisson.PinnedResolventKernel
public import NHBandPoisson.OpenBox

/-! A deterministic open-chain witness with an everywhere-nonzero kernel vector. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

def openKernelParent (a : Fin W) (j : Site W (n+1)) : Site W (n+1) :=
  if h : j.1 = Fin.last n then (Fin.last n,a) else
    (⟨j.1.val+1, by
      have hval : j.1.val ≠ n := fun hn ↦ h (Fin.ext hn)
      have := j.1.isLt
      omega⟩,a)

theorem openAdjacent_openKernelParent (a : Fin W) (j : Site W (n+1)) :
    OpenAdjacent j.1 (openKernelParent a j).1 := by
  by_cases hj : j.1 = Fin.last n
  · simp only [openKernelParent, dite_eq_left hj]
    exact Or.inl hj
  · simp only [openKernelParent, dite_eq_right hj]
    exact Or.inr (Or.inl rfl)

def openKernelParentMatrix (a : Fin W) : BandMatrix W (n+1) :=
  fun j k ↦ if openKernelParent a j = k then 1 else 0

def openKernelTreeMatrix (a : Fin W) : BandMatrix W (n+1) :=
  1 - openKernelParentMatrix a

theorem openKernelTreeMatrix_mulVec (a : Fin W) (v : BandVector W (n+1)) (j : Site W (n+1)) :
    (openKernelTreeMatrix a *ᵥ v) j = v j - v (openKernelParent a j) := by
  have h : (openKernelParentMatrix a *ᵥ v) j = v (openKernelParent a j) := by
    simp [openKernelParentMatrix, Matrix.mulVec, dotProduct, ite_mul]
  rw [openKernelTreeMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, h]

theorem openKernelTreeMatrix_principalMinor_det_ne_zero (a : Fin W) :
    (principalMinor (openKernelTreeMatrix (n := n) a) (Fin.last n,a)).det ≠ 0 := by
  let i : Site W (n+1) := (Fin.last n,a)
  let M := openKernelTreeMatrix (n := n) a
  have hker (v : DeletedSite i → ℂ) (hv : principalMinor M i *ᵥ v = 0) : v = 0 := by
    let w := extendAtZero i v
    have hi : w i = 0 := extendAtZero_at_removed _ _
    have hNext (j : Site W (n+1)) (hj : j ≠ i) : w j = w (openKernelParent a j) := by
      have h := congrFun hv (⟨j,hj⟩ : DeletedSite i)
      rw [principalMinor_mulVec] at h
      change (openKernelTreeMatrix a *ᵥ w) j = 0 at h
      rw [openKernelTreeMatrix_mulVec] at h
      exact sub_eq_zero.mp h
    have hZero (s : ℕ) : ∀ j : Site W (n+1), n-j.1.val = s → w j = 0 := by
      induction s using Nat.strong_induction_on with
      | h s ih =>
        intro j hs
        by_cases hj : j = i
        · subst j
          exact hi
        · rw [hNext j hj]
          by_cases hb : j.1 = Fin.last n
          · simp only [openKernelParent, dite_eq_left hb]
            exact hi
          · have hval : j.1.val ≠ n := fun he ↦ hb (Fin.ext he)
            have hlt : j.1.val < n := by
              have := j.1.isLt
              omega
            have he : (openKernelParent a j).1.val = j.1.val+1 := by
              simp [openKernelParent, hb]
            exact ih (n-(openKernelParent a j).1.val) (by rw [he]; omega)
              (openKernelParent a j) rfl
    funext j
    exact (extendAtZero_at_retained i v j).symm.trans (hZero _ j.val rfl)
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  apply sub_eq_zero.mp
  exact hker (v-w) (by rw [Matrix.mulVec_sub, he, sub_self])

/-- An open supported matrix with the normalized all-ones kernel vector at
any prescribed spectral parameter and any omitted row in the last block. -/
theorem exists_openKernelWitness (a : Fin W) (z : ℂ) :
    ∃ x : OpenDirectedEntry W (n+1) → ℂ,
      (principalMinor (shiftedBandMatrix (assembleOpen x) z) (Fin.last n,a)).det ≠ 0 ∧
      pinnedRowCandidate (assembleOpen x) z (Fin.last n,a) = fun _ ↦ 1 := by
  let M := openKernelTreeMatrix (n := n) a
  let A : BandMatrix W (n+1) := z • 1 + M
  let i : Site W (n+1) := (Fin.last n,a)
  have hA : ∃ x : OpenDirectedEntry W (n+1) → ℂ, assembleOpen x = A := by
    refine ⟨fun p ↦ A p.val.1 p.val.2, ?_⟩
    ext j k
    by_cases h : OpenAdjacent j.1 k.1
    · simp [assembleOpen, h]
    · have hs : j ≠ k := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      have hp : openKernelParent a j ≠ k := fun he ↦ h
        ((congrArg Prod.fst he) ▸ openAdjacent_openKernelParent a j)
      simp [assembleOpen, h, A, M, openKernelTreeMatrix, openKernelParentMatrix, hs, hp]
  obtain ⟨x,hx⟩ := hA
  have hM : shiftedBandMatrix A z = M := by
    change z • 1 + M - z • 1 = M
    abel
  have hdet : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0 := by
    rw [hM]
    exact openKernelTreeMatrix_principalMinor_det_ne_zero a
  refine ⟨x, hx.symm ▸ hdet, ?_⟩
  rw [hx]
  symm
  apply eq_pinnedRowCandidate_of_retainedEquations A z i hdet (fun _ ↦ 1) rfl
  intro j _
  rw [hM, show M = openKernelTreeMatrix a from rfl, openKernelTreeMatrix_mulVec, sub_self]

end NHBandPoisson
