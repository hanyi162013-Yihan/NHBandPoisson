module

public import NHBandPoisson.AlignedBondComparison

/-! Relate the actual local minors to the positive expressions in Appendix C.4. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- The left and right incident bonds correspond to slots zero and two. -/
def bondNeighborIndex (k e : Fin (n + 1)) : Fin 3 :=
  if e = (finRotate (n + 1)).symm k then 0 else 2

theorem bondNeighborIndex_ne_own (k e : Fin (n + 1)) : bondNeighborIndex k e ≠ 1 := by
  unfold bondNeighborIndex
  split_ifs <;> decide

theorem bondNeighborIndex_injOn (k : Fin (n + 1)) :
    Set.InjOn (bondNeighborIndex k) {e | e = k ∨ e = (finRotate (n + 1)).symm k} := by
  intro e he d hd h
  by_cases h₁ : e = (finRotate (n + 1)).symm k
  · by_cases h₂ : d = (finRotate (n + 1)).symm k
    · exact h₁.trans h₂.symm
    · have hn : (0 : Fin 3) ≠ 2 := by decide
      exact (hn (by simpa only [bondNeighborIndex, h₁, h₂, ite_true, ite_false] using h)).elim
  · by_cases h₂ : d = (finRotate (n + 1)).symm k
    · have hn : (2 : Fin 3) ≠ 0 := by decide
      exact (hn (by simpa only [bondNeighborIndex, h₁, h₂, ite_false, ite_true] using h)).elim
    · exact (he.resolve_right h₁).trans (hd.resolve_right h₂).symm

theorem outwardBondShare_eq_neighborIndex (k e : Fin (n + 1)) (p : Fin (n + 1) → ℝ)
    (he : e = k ∨ e = (finRotate (n + 1)).symm k) :
    outwardBondShare k p e = p (cycleNeighbor k (bondNeighborIndex k e)) := by
  by_cases hl : e = (finRotate (n + 1)).symm k
  · simp only [outwardBondShare, bondNeighborIndex, hl, cycleNeighbor, ite_true]
  · have hk := he.resolve_right hl
    subst e
    simp only [outwardBondShare, bondNeighborIndex, hl, ite_false, ite_true, cycleNeighbor,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- The geometric mean of the two masses at an oriented bond. -/
noncomputable def bondGeometricMass (μ : Fin (n + 1) → ℝ) (e : Fin (n + 1)) : ℝ :=
  Real.sqrt (μ e) * Real.sqrt (μ (finRotate (n + 1) e))

theorem sqrt_pinnedProfileMass (x : Fin n → ℝ) (j : Fin (n + 1)) :
    Real.sqrt (pinnedProfileMass x j) = Real.exp (pinnedRealProfile x j / 2) := by
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
  rw [← Real.exp_add, pinnedProfileMass_eq_exp]
  congr 1
  ring

theorem geometricMass_mul_shareRootRatio_eq_neighbor (x : Fin n → ℝ) (k e : Fin (n + 1))
    (he : e = k ∨ e = (finRotate (n + 1)).symm k) :
    let y := (pinnedIncrementEquiv n x).val
    bondGeometricMass (pinnedProfileMass x) e *
      shareRootRatio (y ((finRotate (n + 1)).symm k)) (y k) (bondNeighborIndex k e) =
      pinnedProfileMass x (cycleNeighbor k (bondNeighborIndex k e)) := by
  dsimp only
  by_cases hl : e = (finRotate (n + 1)).symm k
  · subst e
    simp only [bondNeighborIndex, ite_true, shareRootRatio, cycleNeighbor, bondGeometricMass,
      sqrt_pinnedProfileMass, pinnedIncrementEquiv_val, logMassIncrements, Equiv.apply_symm_apply]
    rw [pinnedProfileMass_eq_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · have hk := he.resolve_right hl
    subst e
    simp only [bondNeighborIndex, hl, ite_false, shareRootRatio, cycleNeighbor,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, bondGeometricMass,
      sqrt_pinnedProfileMass, pinnedIncrementEquiv_val, logMassIncrements]
    rw [pinnedProfileMass_eq_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem alignedRowMass_mul_outwardBondShare (a : Fin W) (x : Fin n → ℝ)
    (k e : Fin (n + 1)) (he : e = k ∨ e = (finRotate (n + 1)).symm k) :
    let μ := pinnedProfileMass x
    alignedRowMass a μ (k, a) * outwardBondShare k (alignedRowShare a μ (k, a)) e =
      μ (cycleNeighbor k (bondNeighborIndex k e)) := by
  dsimp only
  rw [outwardBondShare_eq_neighborIndex k e _ he, alignedRowShare, ite_eq_left (cycleNeighbor_adjacent _ _)]
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (alignedRowMass_pos a _ (pinnedProfileMass_pos x) (k, a)).ne'

/-- The local determinant times its row scales equals the local reference
factor times the geometric masses of its assigned bonds. -/
theorem alignedBondMinor_rowMass_mul_eq_referenceLocal {J : Type*} [Fintype J] [DecidableEq J]
    (hn : 3 ≤ n + 1) (a : Fin W) (s : Finset (Site W (n + 1))) (z : ℂ) (x : Fin n → ℝ)
    (k : Fin (n + 1)) (g : J → Fin (n + 1)) (hg : Function.Injective g)
    (hinc : ∀ i, g i = k ∨ g i = (finRotate (n + 1)).symm k) :
    let μ := pinnedProfileMass x
    let y := (pinnedIncrementEquiv n x).val
    let E := Finset.univ.image (fun i ↦ bondNeighborIndex k (g i))
    alignedRowMass a μ (k, a) ^ Fintype.card J *
        ((normalizedAlignedBondMoment a μ s z k).submatrix g g).det.re =
      (∏ i, bondGeometricMass μ (g i)) *
        referenceLocalMinor (y ((finRotate (n + 1)).symm k)) (y k)
          (alignedAmplitudeMultiplier s k) (‖z‖ ^ 2) E := by
  let μ := pinnedProfileMass x
  let y := (pinnedIncrementEquiv n x).val
  let S := alignedRowMass a μ (k, a)
  let p := alignedRowShare a μ (k, a)
  let f (i : J) := bondNeighborIndex k (g i)
  let E := Finset.univ.image f
  let L := localShare (y ((finRotate (n + 1)).symm k)) (y k)
  let T := shareRootRatio (y ((finRotate (n + 1)).symm k)) (y k)
  let P (i : J) := outwardBondShare k p (g i)
  have hf : Function.Injective f := fun i j h ↦ hg (bondNeighborIndex_injOn k (hinc i) (hinc j) h)
  have hp (i : J) : P i = L (f i) := by
    rw [show P i = _ from outwardBondShare_eq_neighborIndex k (g i) p (hinc i)]
    exact alignedRowShare_eq_localShare hn a x k (f i)
  have hq : p k = L 1 := alignedRowShare_eq_localShare hn a x k (1 : Fin 3)
  have hsum : (∑ i, P i) = ∑ j ∈ E, L j := by
    simp only [E]
    rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl fun i _ ↦ hp i
  have hsum' : (∑ j ∈ E, L j) + ∑ j ∈ Eᶜ, L j = 1 := by
    rw [Finset.sum_add_sum_compl]
    exact sum_localShare _ _
  have hfac : S ^ Fintype.card J * ∏ i, P i =
      (∏ i, bondGeometricMass μ (g i)) * ∏ j ∈ E, T j := by
    simp only [E, Finset.prod_image hf.injOn, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ i, S * P i := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact (alignedRowMass_mul_outwardBondShare a x k (g i) (hinc i)).trans
          (geometricMass_mul_shareRootRatio_eq_neighbor x k (g i) (hinc i)).symm
  dsimp only
  rw [normalizedAlignedBondMoment_eq_bondLocalMoment hn, bondLocalMoment_submatrix _ hg, det_bondLocalMoment]
  · simp only [Complex.ofReal_re, Function.comp_apply]
    change S ^ Fintype.card J * ((∏ i, P i) *
      (1 + (alignedSpectralWeight a μ s k * ‖z‖ ^ 2 - 1) * ∑ i, P i)) =
      (∏ i, bondGeometricMass μ (g i)) *
        ((∏ j ∈ E, T j) * ((∑ j ∈ Eᶜ, L j) + alignedAmplitudeMultiplier s k * ‖z‖ ^ 2 *
          L 1 * (∑ j ∈ E, L j)))
    rw [← mul_assoc, hfac, hsum, alignedSpectralWeight, show alignedRowShare a μ (k, a) k = L 1 from hq,
      mul_assoc]
    congr 1
    have H : (∑ j ∈ Eᶜ, L j) = 1 - ∑ j ∈ E, L j := by linarith only [hsum']
    rw [H]
    ring
  · exact fun i ↦ norm_outwardBondSign k (g i)

end NHBandPoisson
