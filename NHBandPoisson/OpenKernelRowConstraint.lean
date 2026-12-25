module

public import NHBandPoisson.OpenKernelRetainedRows
public import NHBandPoisson.FixedKernelChart

/-! The normalized kernel equation on each retained row. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The normalized vector extending the free chart coordinates. -/
def fixedKernelPinnedVector (i : Site W ℓ) (x : DeletedSite i → ℂ) : BandVector W ℓ :=
  Pi.single i 1 + extendAtZero i x

@[simp] theorem fixedKernelPinnedVector_pin (i : Site W ℓ) (x : DeletedSite i → ℂ) :
    fixedKernelPinnedVector i x i = 1 := by simp [fixedKernelPinnedVector]

@[simp] theorem fixedKernelPinnedVector_retained (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (r : DeletedSite i) : fixedKernelPinnedVector i x r.val = x r := by
  simp [fixedKernelPinnedVector, Pi.single_eq_of_ne r.property]

/-- Dividing a retained row equation by its own vector coordinate makes
the diagonal coefficient one. -/
noncomputable def fixedKernelRowCoefficients (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (r : DeletedSite i) (j : OpenKernelActive r.val) : ℂ :=
  fixedKernelPinnedVector i x j.val / x r

theorem fixedKernelRowCoefficients_at_diag (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (r : DeletedSite i) (hx : x r ≠ 0) :
    fixedKernelRowCoefficients i x r (openKernelDiagonalLabel r.val) = 1 := by
  change fixedKernelPinnedVector i x r.val / x r = _
  rw [fixedKernelPinnedVector_retained, div_self hx]

theorem assembleOpenKernelRows_mulVec_retained (i : Site W ℓ)
    (x : OpenKernelRetainedRows i) (y : OpenKernelActive i → ℂ) (v : BandVector W ℓ) (r : DeletedSite i) :
    (assembleOpenKernelRows i x y *ᵥ v) r.val =
      gaussianRowAction (fun j : OpenKernelActive r.val ↦ v j.val) (x r) := by
  let A := assembleOpenKernelRows i x y
  change (∑ j : Site W ℓ, A r.val j * v j) = _
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Site W ℓ ↦ OpenAdjacent r.val.1 j.1), A r.val j * v j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _) 
      intro j _ hj
      have hn : ¬ OpenAdjacent r.val.1 j.1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [A, assembleOpenKernelRows, hn]
    _ = ∑ j : OpenKernelActive r.val, A r.val j.val * v j.val := by
      symm
      simpa using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun j : Site W ℓ ↦ OpenAdjacent r.val.1 j.1) (fun j ↦ A r.val j * v j)
    _ = _ := by
      unfold gaussianRowAction
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [A, assembleOpenKernelRows, dite_eq_left j.property, dite_eq_right r.property]
        exact mul_comm _ _

theorem fixedKernelMinor_mulVec_add_col (O : BandMatrix W ℓ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (r : DeletedSite i) :
    (principalMinor O i *ᵥ x) r + fixedKernelColumn O i r =
      (O *ᵥ fixedKernelPinnedVector i x) r.val := by
  rw [principalMinor_mulVec, fixedKernelPinnedVector, Matrix.mulVec_add, Matrix.mulVec_single_one,
    Pi.add_apply, Matrix.col_apply]
  exact add_comm _ _

theorem fixedKernelDiagonal_eq_openKernelRowSolution (z : ℂ) (i : Site W ℓ)
    (b : OpenKernelOtherEntry i → ℂ) (x : DeletedSite i → ℂ) (r : DeletedSite i)
    (hx : x r ≠ 0) :
    fixedKernelDiagonal (assembleOpenKernelOther i b) z i x r =
      z - gaussianOffPinAction (fixedKernelRowCoefficients i x r) (openKernelDiagonalLabel r.val)
        ((splitOpenKernelRows i b).1 r) := by
  let O := assembleOpenKernelOther i b
  let v := fixedKernelPinnedVector i x
  let a := fixedKernelRowCoefficients i x r
  let p := openKernelDiagonalLabel r.val
  let y := (splitOpenKernelRows i b).1
  let t := (splitOpenKernelRows i b).2
  let rows (s : DeletedSite i) := insertPinnedRow (openKernelDiagonalLabel s.val) (y s,0)
  have hzero : extendAtZero i (0 : DeletedSite i → ℂ) = 0 := by funext j; simp [extendAtZero]
  have hO : assembleOpenKernelRows i rows t = O := by
    have h := assembleOpenKernelRows_insertPinnedRow i 0 b
    change assembleOpenKernelRows i rows t = O + Matrix.diagonal (extendAtZero i 0) at h
    have hd : Matrix.diagonal (0 : BandVector W ℓ) = 0 := by
      ext j k
      simp [Matrix.diagonal_apply]
    rw [hzero, hd, add_zero] at h
    exact h
  change z - ((principalMinor O i *ᵥ x) r + fixedKernelColumn O i r) / x r =
    z - gaussianOffPinAction a p (y r)
  rw [fixedKernelMinor_mulVec_add_col, ← hO, assembleOpenKernelRows_mulVec_retained]
  have hScale : gaussianRowAction (fun j : OpenKernelActive r.val ↦ v j.val) (rows r) / x r =
      gaussianRowAction a (rows r) := by
    unfold gaussianRowAction
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change v j.val * rows r j / x r = (v j.val / x r) * rows r j
      ring
  rw [hScale]
  have hpin : a p = 1 := fixedKernelRowCoefficients_at_diag i x r hx
  change z - gaussianRowAction a (insertPinnedRow p (y r,0)) = _
  rw [gaussianRowAction_insertPinnedRow a p hpin, add_zero]

theorem assembleOpenKernelSplit_fixedKernelDiagonal (z : ℂ) (i : Site W ℓ)
    (b : OpenKernelOtherEntry i → ℂ) (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    assembleOpenKernelSplit i (fixedKernelDiagonal (assembleOpenKernelOther i b) z i x,b) =
      assembleOpenKernelRows i
        (fun r ↦ solvedGaussianRow (fixedKernelRowCoefficients i x r) (openKernelDiagonalLabel r.val)
          z ((splitOpenKernelRows i b).1 r)) (splitOpenKernelRows i b).2 := by
  rw [← assembleOpenKernelRows_insertPinnedRow]
  congr 1
  funext r
  rw [solvedGaussianRow, fixedKernelDiagonal_eq_openKernelRowSolution z i b x r (hx r)]

end NHBandPoisson
