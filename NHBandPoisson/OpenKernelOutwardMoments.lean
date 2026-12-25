module

public import NHBandPoisson.OpenKernelAlignedProjection

/-! Explicit mass-weighted row moments on the outward amplitude columns. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem kernelCofactorRowMean_aligned_outward (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (pin dropped r : Site W ℓ) (hr : r ≠ dropped) (j : Fin ℓ)
    (hj : OpenAdjacent r.1 j) (hjn : j ≠ r.1) :
    kernelCofactorRowMean z (alignedVector a μ) pin dropped r (j,a) =
      if r.2=a then
        z * (Real.sqrt (μ r.1) : ℂ) * (Real.sqrt (μ j) : ℂ) /
          (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
      else 0 := by
  have hn : r ≠ (j,a) := fun e ↦ hjn (congrArg Prod.fst e).symm
  by_cases ha : r.2=a
  · have hA : (∑ k : OpenKernelActive r, ‖alignedVector a μ k.val‖^2) =
        openKernelNeighborMass (alignedVector a μ) r.1 := openKernelActive_lengthSq_eq_neighborMass _ _
    unfold kernelCofactorRowMean
    rw [ite_eq_right hr,ite_eq_left ha]
    simp only [dite_eq_left hj,ite_eq_right hn,sub_zero,gaussianRowLift,hA]
    simp [alignedVector,ha]; ring
  · rw [kernelCofactorRowMean_aligned_transverse_row a z μ pin dropped r (j,a) hr ha,
      ite_eq_right ha,ite_eq_right hn,neg_zero]

/-- Once amplitudes are multiplied by their square-root masses, their
centered covariance and their rank-one mean have the exact local forms
used in the allocation expansion. -/
theorem kernelCofactorRowSecondMoment_weighted_outward (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (pin dropped r : Site W ℓ) (hr : r ≠ dropped) (j l : Fin ℓ)
    (hj : OpenAdjacent r.1 j) (hl : OpenAdjacent r.1 l)
    (hjn : j ≠ r.1) (hln : l ≠ r.1)
    (hS : 0 < openKernelNeighborMass (alignedVector a μ) r.1) :
    let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
    (Real.sqrt (μ j) : ℂ) * (Real.sqrt (μ l) : ℂ) *
      kernelCofactorRowSecondMoment z (alignedVector a μ) pin dropped r (j,a) (l,a) =
      (entryVariance W : ℂ) * ((if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S) +
      if r.2=a then ((‖z‖^2 : ℝ) : ℂ) * (μ r.1 : ℂ) * (μ j : ℂ) * (μ l : ℂ) / S^2 else 0 := by
  let S := (openKernelNeighborMass (alignedVector a μ) r.1 : ℂ)
  let s (b : Fin ℓ) := (Real.sqrt (μ b) : ℂ)
  have hS' : S ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hs (b : Fin ℓ) : s b^2 = (μ b : ℂ) := by
    unfold s
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hμ b)]
  have hv (b : Fin ℓ) : alignedVector a μ (b,a) = s b := by simp [alignedVector,s]
  have hStar (b : Fin ℓ) : conj (s b) = s b := Complex.conj_ofReal _
  have hSstar : conj S = S := Complex.conj_ofReal _
  have hZ : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow,Complex.mul_conj']
  have hDiag : s j*s l*(if j=l then (1 : ℂ) else 0) =
      if j=l then (μ j : ℂ) else 0 := by
    by_cases h : j=l
    · subst l
      simpa [pow_two] using hs j
    · simp [h]
  have hC : s j*s l*((if j=l then (1 : ℂ) else 0) - s j*s l/S) =
      (if j=l then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/S := by
    rw [mul_sub,hDiag]
    congr 1
    calc
      _ = s j^2*s l^2/S := by ring
      _ = _ := by rw [hs,hs]
  have hM : s j*s l*(kernelCofactorRowMean z (alignedVector a μ) pin dropped r (j,a) *
      conj (kernelCofactorRowMean z (alignedVector a μ) pin dropped r (l,a))) =
      if r.2=a then ((‖z‖^2 : ℝ) : ℂ) * (μ r.1 : ℂ) * (μ j : ℂ) * (μ l : ℂ) / S^2 else 0 := by
    rw [kernelCofactorRowMean_aligned_outward a z μ pin dropped r hr j hj hjn,
      kernelCofactorRowMean_aligned_outward a z μ pin dropped r hr l hl hln]
    change s j*s l*((if r.2=a then z*s r.1*s j/S else 0) *
      conj (if r.2=a then z*s r.1*s l/S else 0)) = _
    by_cases ha : r.2=a
    · simp only [ite_eq_left ha,map_div₀,map_mul,hStar,hSstar]
      calc
        _ = (z*conj z)*s r.1^2*s j^2*s l^2/S^2 := by field_simp [hS']
        _ = _ := by rw [hZ,hs,hs,hs]
    · simp [ha]
  dsimp only
  rw [kernelCofactorRowSecondMoment_projection z _ _ _ _ _ _ hS]
  have hIf : r ≠ dropped ∧ OpenAdjacent r.1 (j,a).1 ∧ OpenAdjacent r.1 (l,a).1 :=
    ⟨hr,hj,hl⟩
  rw [ite_eq_left hIf,hv,hv,hStar]
  simp only [Prod.mk.injEq,and_true]
  change s j*s l * ((entryVariance W : ℂ) * ((if j=l then 1 else 0)-s j*s l/S) +
    kernelCofactorRowMean z (alignedVector a μ) pin dropped r (j,a) *
      conj (kernelCofactorRowMean z (alignedVector a μ) pin dropped r (l,a))) = _
  rw [mul_add,mul_left_comm (s j*s l),hC,hM]

end NHBandPoisson
