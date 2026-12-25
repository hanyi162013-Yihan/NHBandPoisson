module

public import NHBandPoisson.ExpandedPhaseMultiplier
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-! The independent tilted-phase inequality with the exponent from
Lemma 8.1 of the expanded paper. -/

@[expose] public section

namespace NHBandPoisson

/-- Lemma 8.1 for an arbitrary complex polynomial of degree at most `d` in
each phase. There are `n` phases and `n+1` coefficients. The coefficient
`v₀` multiplies the empty prefix and has tilt zero. -/
theorem expanded_lemma8_1 (d : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} (ξ : Fin n → ℂ) (v₀ : ℂ) (v : Fin n → ℂ)
      (P : MvPolynomial (Fin n) ℂ), (∀ i, P.degreeOf i ≤ d) →
    let p := fun θ : Fin n → PhaseAngleCircle ↦
      MvPolynomial.eval (fun i ↦ phaseOnAngle (θ i)) P
    phaseCircleL2Norm ξ (fun θ ↦ (phaseCirclePrefixMultiplier v₀ v θ)^2 * p θ) ≤
      C * (‖v₀‖^2 + ∑ i, (1 + ‖ξ i‖)^(d+2) * ‖v i‖^2) * phaseCircleL2Norm ξ p := by
  refine ⟨ExpandedPhase.multiplierConstant (d+2) * ExpandedPhase.multiplierConstant (d+1),
    by unfold ExpandedPhase.multiplierConstant phaseRealInterpolationConstant; positivity, ?_⟩
  intro n ξ v₀ v P hP p
  let c (r : ↥P.support) := P.coeff r.val
  let k (r : ↥P.support) (i : Fin n) : ℤ := r.val i
  have hk (r : ↥P.support) (i : Fin n) : (0:ℤ) ≤ k r i ∧ k r i ≤ 0+d := by
    have hd := MvPolynomial.degreeOf_le_iff.mp (hP i) _ r.property
    unfold k
    omega
  have hp : p = phaseCircleLaurentPolynomial c k := by
    funext θ
    unfold p phaseCircleLaurentPolynomial
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort]
    simp only [c, k, zpow_natCast]
  rw [hp]
  exact ExpandedPhase.phaseCircleL2Norm_prefixMultiplier_fourth d ξ v₀ v c k (fun _ ↦ 0) hk

end NHBandPoisson
