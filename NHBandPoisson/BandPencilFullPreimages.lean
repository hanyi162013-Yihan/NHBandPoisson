module

public import NHBandPoisson.BandPencilFullRootCount
public import NHBandPoisson.BandPencilCompanionCount

/-! The full sampled pencil count is bounded by the actual companion
count of the row-resolvent quotient. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Polynomial Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

set_option maxHeartbeats 1500000 in
theorem bandPencilFullRootCount_le_sampledCompanionCount (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x y : J → ℂ) (z : ℂ) (r : ℝ)
    (hA : ∀ k, A i k=0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det≠0)
    (hNot : (shiftedDetPolynomial (addGaussianRow A i e x)).eval z≠0)
    (hN : gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) x-z≠0 ∨
      gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) y≠0)
    (hc : ∀ w, (shiftedDetPolynomial (addGaussianRow A i e x)).eval w=0 →
      (rowReplacementDetPolynomial (addGaussianRow A i e x) i (embeddedGaussianRow e y)).eval w≠0) :
    let b (j : J) := pinnedRowCandidate A z i (e j)
    bandPencilFullRootCount A i e z z (2*r) (gaussianPencilRow b z (x,y))≤
      (bandPencilCompanionCount (addGaussianRow A i e x) i (embeddedGaussianRow e y) z r:ℝ≥0∞) := by
  intro b
  let X := addGaussianRow A i e x
  let v := embeddedGaussianRow e y
  let p := gaussianPencilRow b z (x,y)
  let P := rowResolventPencil X i v z
  let T : Set ℂ := {w | w∈ball z (2*r) ∧ w≠z ∧ bandPencilValue A i e p.1 p.2 w=0}
  let S : Set ℂ := {u | u∈closedBall (0:ℂ) (2*r) ∧ P.IsRoot (z+u) ∧
    0<‖u‖*‖(shiftedDetPolynomial X).eval (z+u)‖}
  have hP : P≠0 := by
    have hCard : 0<Fintype.card (Site W ℓ) := Fintype.card_pos_iff.mpr ⟨i⟩
    let j : Fin (Fintype.card (Site W ℓ)) := ⟨0,hCard⟩
    let w := orderedEigenvalues X j
    have hw : (shiftedDetPolynomial X).eval w=0 :=
      (eval_shiftedDetPolynomial_eq_zero_iff_isRoot X w).mpr (orderedEigenvalues_isRoot X j)
    have hNW : P.eval w≠0 := by
      unfold P rowResolventPencil
      simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,hw,mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hNot (hc w hw))
    exact fun h ↦ hNW (by rw [h,Polynomial.eval_zero])
  have hS : S.Finite := by
    have hRoots := Polynomial.finite_setOfPred_isRoot hP
    refine (hRoots.preimage (add_right_injective z).injOn).subset ?_
    intro u hu
    exact hu.2.1
  have hSub : (fun w : ℂ ↦ w-z) '' T⊆S := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := hu
    have hRoot : P.IsRoot w := by
      change P.eval w=0
      unfold P X v
      rw [eval_rowResolventPencil_eq_sampledBandPencil A i e x y z w hA hz hN]
      change _*bandPencilValue A i e p.1 p.2 w=0
      rw [hw.2.2,mul_zero]
    have hReg := (rowResolventPencil_isRoot_iff_regular_preimage X i v z w hNot hc).mp hRoot
    have hEq : z+(w-z)=w := by abel
    refine ⟨?_,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (mem_ball.mp hw.1).le
    · rw [hEq]
      exact hRoot
    · rw [hEq]
      exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.2.1)) (norm_pos_iff.mpr hReg.1)
  have hCount : T.encard≤S.encard := by
    rw [← (show Function.Injective (fun w : ℂ ↦ w-z) from sub_left_injective).encard_image T]
    exact Set.encard_le_encard hSub
  change (T.encard:ℝ≥0∞)≤(S.ncard:ℝ≥0∞)
  exact (ENat.toENNReal_mono hCount).trans_eq (by rw [← hS.cast_ncard_eq]; simp)

end NHBandPoisson
