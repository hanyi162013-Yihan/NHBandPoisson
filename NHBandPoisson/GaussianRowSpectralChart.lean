module

public import NHBandPoisson.PinDiagonalSpectralAveraging
public import NHBandPoisson.GaussianPinnedRowSplit

/-! Identify the scalar spectral chart with the solution of the Gaussian row constraint. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem addGaussianRow_insertPinnedRow (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (p : J) (hp : e p = i) (y : RowOffPin p → ℂ) (d : ℂ) :
    addGaussianRow A i e (insertPinnedRow p (y,d)) =
      addPinDiagonal (addGaussianRow A i e (insertPinnedRow p (y,0))) i d := by
  unfold addGaussianRow addPinDiagonal
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
    ← Finset.sum_erase_add (f := fun j ↦ Matrix.single i (e j) (insertPinnedRow p (y,0) j))
      _ (Finset.mem_univ p)]
  have hSum : (∑ j ∈ Finset.univ.erase p, Matrix.single i (e j) (insertPinnedRow p (y,d) j)) =
      ∑ j ∈ Finset.univ.erase p, Matrix.single i (e j) (insertPinnedRow p (y,0) j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [insertPinnedRow, dite_eq_left (Finset.ne_of_mem_erase hj)]
  rw [hSum]
  simp only [insertPinnedRow, dite_eq_right (not_not.mpr rfl), hp, Matrix.single_zero, add_zero]

theorem eval_charpoly_eq_det_neg_shifted (A : BandMatrix W ℓ) (z : ℂ) :
    A.charpoly.eval z = (-(shiftedBandMatrix A z)).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  rw [shiftedBandMatrix, neg_sub]
  congr 1
  ext j k
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

theorem eval_principalMinor_charpoly_ne_zero_iff (A : BandMatrix W ℓ) (i : Site W ℓ) (z : ℂ) :
    (principalMinor A i).charpoly.eval z ≠ 0 ↔ (principalMinor (shiftedBandMatrix A z) i).det ≠ 0 := by
  rw [principalMinor_shiftedBandMatrix, Matrix.eval_charpoly]
  have he : Matrix.scalar (DeletedSite i) z - principalMinor A i = -(principalMinor A i - z • 1) := by
    rw [neg_sub]
    congr 1
    ext j k
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, Matrix.det_neg, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem pinSpectralParameter_eq_rowSolution (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (p : J) (hp : e p = i) (y : RowOffPin p → ℂ) (z : ℂ)
    (hA : ∀ j, A i j = 0) (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    pinSpectralParameter (addGaussianRow A i e (insertPinnedRow p (y,0))) i z =
      z - gaussianOffPinAction (fun j ↦ pinnedRowCandidate A z i (e j)) p y := by
  let a (j : J) := pinnedRowCandidate A z i (e j)
  let B := addGaussianRow A i e (insertPinnedRow p (y,0))
  let d := z - gaussianOffPinAction a p y
  have hB' : (principalMinor (shiftedBandMatrix B z) i).det ≠ 0 := by
    rwa [show principalMinor (shiftedBandMatrix B z) i = _ from
      shiftedPrincipalMinor_addGaussianRow A z i e _]
  have hQ := (eval_principalMinor_charpoly_ne_zero_iff B i z).mpr hB'
  apply ((isRoot_addPinDiagonal_iff_eq_parameter B i z d hQ).mp ?_).symm
  have ha : a p = 1 := by simp [a, hp]
  have hR₀ : pinnedRowResidual A z i = -z := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [Matrix.mulVec, dotProduct, hA]
  let C := addGaussianRow A i e (insertPinnedRow p (y,d))
  have hC : C = addPinDiagonal B i d := addGaussianRow_insertPinnedRow A i e p hp y d
  have hRes : pinnedRowResidual C z i = 0 := by
    rw [show C = addGaussianRow A i e (insertPinnedRow p (y,d)) from rfl,
      pinnedRowResidual_addGaussianRow, gaussianRowAction_insertPinnedRow a p ha, hR₀]
    unfold d
    ring
  have hMinor : (principalMinor (shiftedBandMatrix C z) i).det ≠ 0 := by
    rwa [show principalMinor (shiftedBandMatrix C z) i = _ from
      shiftedPrincipalMinor_addGaussianRow A z i e _]
  change (addPinDiagonal B i d).charpoly.eval z = 0
  rw [← hC, eval_charpoly_eq_det_neg_shifted, Matrix.det_neg,
    det_shiftedBandMatrix_eq_residual_mul_minor C z i hMinor, hRes, zero_mul, mul_zero]

theorem measurable_pinnedRowCandidate_joint (i : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ pinnedRowCandidate p.1 p.2 i) := by
  let M (p : BandMatrix W ℓ × ℂ) := shiftedBandMatrix p.1 p.2
  have hM : Measurable M := by
    apply Measurable.of_eval_matrix
    intro j k
    exact (measurable_fst.eval_matrix (i := j) (j := k)).sub
      (measurable_snd.mul_const ((1 : BandMatrix W ℓ) j k))
  have hB : Measurable (fun p ↦ principalMinor (M p) i) := by
    apply Measurable.of_eval_matrix
    intro j k
    exact hM.eval_matrix
  let G (p : BandMatrix W ℓ × ℂ) := (principalMinor (M p) i)⁻¹
  have hG : Measurable G := measurable_complexMatrixInverse.comp hB
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [pinnedRowCandidate_at_pin]
    exact measurable_const
  · let q : DeletedSite i := ⟨j,hj⟩
    have hMv : Measurable (fun p ↦ (G p *ᵥ fun k : DeletedSite i ↦ M p k.val i) q) := by
      change Measurable (fun p ↦ ∑ k : DeletedSite i, G p q k * M p k.val i)
      apply Finset.measurable_fun_sum
      intro k _
      have h₁ : Measurable (fun p ↦ G p q k) := hG.eval_matrix
      have h₂ : Measurable (fun p ↦ M p k.val i) := hM.eval_matrix
      exact h₁.mul h₂
    have he (p : BandMatrix W ℓ × ℂ) :
        pinnedRowCandidate p.1 p.2 i j = -(G p *ᵥ fun k : DeletedSite i ↦ M p k.val i) q := by
      change ((Pi.single i 1 + extendAtZero i (-(G p *ᵥ fun k : DeletedSite i ↦ M p k.val i))) : BandVector W ℓ) q.val = _
      rw [Pi.add_apply, extendAtZero_at_retained, Pi.single_eq_of_ne hj, zero_add, Pi.neg_apply]
    simp_rw [he]
    exact hMv.neg

end NHBandPoisson
