module

public import NHBandPoisson.GinibreUnitaryLogChart
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The local logarithm of a product has derivative equal to addition at the identity. -/

@[expose] public noncomputable section

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology RightActions

namespace NHBandPoisson

theorem ginibreLogProduct_hasStrictFDerivAt {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {L : A → A}
    (hL : HasStrictFDerivAt L (1 : A →L[ℂ] A) 1) :
    HasStrictFDerivAt
      (fun p : A × A ↦ (-Complex.I) • L (exp (Complex.I • p.1)*exp (Complex.I • p.2)))
      (ContinuousLinearMap.fst ℂ A A + ContinuousLinearMap.snd ℂ A A) (0 : A × A) := by
  let a : A × A → A := fun p ↦ exp (Complex.I • p.1)
  let b : A × A → A := fun p ↦ exp (Complex.I • p.2)
  let da := Complex.I • ContinuousLinearMap.fst ℂ A A
  let db := Complex.I • ContinuousLinearMap.snd ℂ A A
  have hScale₁ : HasStrictFDerivAt (fun p : A × A ↦ Complex.I • p.1) da 0 :=
    hasStrictFDerivAt_fst.const_smul Complex.I
  have hScale₂ : HasStrictFDerivAt (fun p : A × A ↦ Complex.I • p.2) db 0 :=
    hasStrictFDerivAt_snd.const_smul Complex.I
  have hExp : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℂ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  have ha : HasStrictFDerivAt a da 0 := by
    have h₁ : (fun p : A × A ↦ Complex.I • p.1) 0 = 0 := smul_zero _
    have hE : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℂ] A)
        ((fun p : A × A ↦ Complex.I • p.1) 0) := h₁.symm ▸ hExp
    have hComp := hE.comp (f := fun p : A × A ↦ Complex.I • p.1) 0 hScale₁
    change HasStrictFDerivAt a da 0 at hComp
    exact hComp
  have hb : HasStrictFDerivAt b db 0 := by
    have h₂ : (fun p : A × A ↦ Complex.I • p.2) 0 = 0 := smul_zero _
    have hE : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℂ] A)
        ((fun p : A × A ↦ Complex.I • p.2) 0) := h₂.symm ▸ hExp
    have hComp := hE.comp (f := fun p : A × A ↦ Complex.I • p.2) 0 hScale₂
    change HasStrictFDerivAt b db 0 at hComp
    exact hComp
  have ha₀ : a 0 = 1 := by simp [a]
  have hb₀ : b 0 = 1 := by simp [b]
  have hMul : HasStrictFDerivAt (fun p ↦ a p*b p) (db+da) 0 := by
    have h := ha.fun_mul' hb
    rw [ha₀,hb₀,one_smul] at h
    have hRight : da <• (1:A) = da := by
      apply ContinuousLinearMap.ext
      intro p
      change da p * 1 = da p
      exact mul_one _
    rwa [hRight] at h
  have hOne : (fun p ↦ a p*b p) 0 = 1 := by simp only [ha₀,hb₀,one_mul]
  have hL' := hL
  rw [← hOne] at hL'
  have h := ((hL'.comp 0 hMul).const_smul (-Complex.I))
  have hD : (-Complex.I) • (1 : A →L[ℂ] A).comp (db+da) =
      ContinuousLinearMap.fst ℂ A A + ContinuousLinearMap.snd ℂ A A := by
    apply ContinuousLinearMap.ext
    intro p
    change (-Complex.I) • (Complex.I • p.2 + Complex.I • p.1) = p.1 + p.2
    rw [smul_add,smul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,one_smul,add_comm]
  rw [hD] at h
  exact h

private theorem ginibreLogProduct_partial_lipschitz {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {L : A → A}
    (hL : HasStrictFDerivAt L (1 : A →L[ℂ] A) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : A, ‖x‖ < δ → ‖y‖ < δ → ‖z‖ < δ →
      ‖(-Complex.I) • L (exp (Complex.I • x)*exp (Complex.I • z)) -
        (-Complex.I) • L (exp (Complex.I • y)*exp (Complex.I • z))‖ ≤ (1+ε)*‖x-y‖ := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((ginibreLogProduct_hasStrictFDerivAt hL).isLittleO.bound hε)
  refine ⟨δ,hδ,fun x y z hx hy hz ↦ ?_⟩
  have hp : ((x,z),(y,z)) ∈ Metric.ball (0 : (A × A) × (A × A)) δ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def]
    exact max_lt (max_lt hx hz) (max_lt hy hz)
  have hR := h _ hp
  change ‖(-Complex.I) • L (exp (Complex.I • x)*exp (Complex.I • z)) -
      (-Complex.I) • L (exp (Complex.I • y)*exp (Complex.I • z)) - (x-y+(z-z))‖ ≤
      ε*(max ‖x-y‖ ‖z-z‖) at hR
  simp only [sub_self,add_zero,norm_zero,max_eq_left (norm_nonneg (x-y))] at hR
  calc
    _ ≤ ‖(-Complex.I) • L (exp (Complex.I • x)*exp (Complex.I • z)) -
          (-Complex.I) • L (exp (Complex.I • y)*exp (Complex.I • z)) - (x-y)‖ + ‖x-y‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ ε*‖x-y‖+‖x-y‖ := add_le_add_left hR _
    _ = _ := by ring

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreHermitianLogProduct (x z : M) : M :=
  ginibreHermitianLogNear
    (ginibreMatrixExponential (Complex.I • x)*ginibreMatrixExponential (Complex.I • z))

theorem exists_ginibreHermitianLogProduct_partial_lipschitz {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : M, ‖x‖ < δ → ‖y‖ < δ → ‖z‖ < δ →
      ‖ginibreHermitianLogProduct x z-ginibreHermitianLogProduct y z‖ ≤ (1+ε)*‖x-y‖ :=
  ginibreLogProduct_partial_lipschitz (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)) hε

end NHBandPoisson
