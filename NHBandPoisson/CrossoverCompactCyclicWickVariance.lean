module

public import NHBandPoisson.CrossoverCompactWickCyclicRowCovariance

/-! Exact second moment of the normalized compact Wick score on
the finite ring, reduced to the sum of its scalar lag contractions. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin k

def crossoverCompactCyclicWickCrossing {L : ℕ} [NeZero L] (w : ℕ→ℝ) (h : Fin L) : ℝ :=
  let x (j : Fin L) := crossoverScalarFilterLagCovariance L w j.val
  crossoverCompactCubicCrossing (x h) (x (h+1)) (x (h-1)) (x h)

set_option maxHeartbeats 8000000 in
theorem integral_sq_crossoverCompactWickScore_cyclic (k L : ℕ) [NeZero L] (w : ℕ→ℝ) :
    let μ := Measure.pi (fun _ : Fin L×I[k] ↦ gaussianReal 0 1)
    (∫ x,(crossoverCompactWickScore (crossoverCompactHermitianBasis k) w L x)^2 ∂μ)=
      (((k:ℝ)^3+k)/2)/(54:ℝ)^2*(∑ j : Fin L,crossoverCompactCyclicWickCrossing w j) := by
  intro μ
  let D := (((k:ℝ)^3+k)/2)/(54:ℝ)^2
  let A := @crossoverCompactCyclicWickRows L w L
  let X (i : Fin L) := crossoverCompactWickLocalScore k (A i)
  let F := @crossoverCompactCyclicWickCrossing L _ w
  have hI (i j : Fin L) : Integrable (fun x ↦ X i x*X j x) μ :=
    (integrable_and_integral_crossoverCompactWickLocalScore_mul k (A i) (A j)).1
  have hM (i j : Fin L) : (∫ x,X i x*X j x ∂μ)=D*F (j-i) := by
    have h := (integrable_and_integral_crossoverCompactWickLocalScore_mul k (A i) (A j)).2
    have hR (p : Fin L) : ((finRotate L).symm^1) p=p-1 := by
      rw [finRotate_symm_pow_apply_sub_cast]
      rfl
    have h₀ (p : Fin L) : ((finRotate L).symm^0) p=p := rfl
    have hRow (a b : Fin 2) := sum_crossoverCompactCyclicWickRows_mul w i j a b
    change (∫ x,X i x*X j x ∂μ)=
      D*crossoverCompactCubicCrossing (∑ t,A i 0 t*A j 0 t) (∑ t,A i 0 t*A j 1 t)
        (∑ t,A i 1 t*A j 0 t) (∑ t,A i 1 t*A j 1 t) at h
    exact h.trans (by
      rw [hRow,hRow,hRow,hRow]
      simp only [Fin.val_zero,Fin.val_one,Nat.sub_zero,
        Nat.sub_self,hR,h₀]
      unfold F crossoverCompactCyclicWickCrossing
      simp only [show j-1-(i-1)=j-i by abel,
        show j-(i-1)=j-i+1 by abel,show j-1-i=j-i-1 by abel])
  have hSq (x : Fin L×I[k]→ℝ) :
      (crossoverCompactWickScore (crossoverCompactHermitianBasis k) w L x)^2=
        (L:ℝ)⁻¹*(∑ i,∑ j,X i x*X j x) := by
    rw [crossoverCompactWickScore_eq_sum_localScore,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg L)]
    change (L:ℝ)⁻¹*(∑ i,X i x)^2=_
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hSum (i : Fin L) : (∑ j,D*F (j-i))=D*(∑ j,F j) := by
    let e : Equiv.Perm (Fin L) := Equiv.addRight (-i)
    have he (j : Fin L) : e j=j-i := by simp [e,sub_eq_add_neg]
    simp only [← he]
    rw [Equiv.sum_comp e (fun j ↦ D*F j),Finset.mul_sum]
  simp_rw [hSq,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),hM,hSum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L)),one_mul]

end NHBandPoisson
