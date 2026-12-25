module

public import NHBandPoisson.RevisedOpenSwitch
public import NHBandPoisson.RevisedRingDeterminant

/-! Sum the two-mark cancellation over a general polynomial kernel.
For the path take the ordinary adjugate and for the ring take its
coefficient of the extra rank-one parameter. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {I E : Type*} [DecidableEq I] [Fintype I] [Fintype E]
  {P : I → I → Prop} [DecidableRel P] {χ ψ : Table I → ℝ} {K : ℝ} {ε : E → ℝ}
  {e : E → Endpoints I} {c w : E → Bool → ℝ}

/-- All tests refer to individual cells or cutoff values at tables
within two steps. No division by a table weight occurs. -/
structure SwitchBounds (P : I → I → Prop) (e : E → Endpoints I)
    (c w : E → Bool → ℝ) (χ ψ : Table I → ℝ) (K : ℝ) (ε : E → ℝ) : Prop where
  support : ∀ i, (e i).supported P
  weights : ∀ i s, 0 ≤ w i s
  positive : ∀ B, 0 ≤ ψ B
  scale : ∀ i, 0 ≤ ε i
  localBound : ∀ i j, (∃ s, c i s ≠ 0) → (∃ u, c j u ≠ 0) → ∀ B : Table I,
    (∃ s u, χ ((e i).lower ((e j).lower B u) s) ≠ 0) →
      (e i).FirstBound B (c i) (w i) K (ε i) ∧
      (e j).FirstBound B (c j) (w j) K (ε j) ∧
      Endpoints.CutoffBound (e i) (e j) B χ ψ (ε i) (ε j) ∧
      ∀ s, 2 ≤ (e i).count B s → 1 ≤ ε i * ε j * (e i).count B s

omit [Fintype E] in
theorem SwitchBounds.pair (h : SwitchBounds P e c w χ ψ K ε) (a t : I → ℕ)
    (i j : E) (p : MvPolynomial I ℝ) :
    |functional P a t χ ((e i).term (c i) * (e j).term (c j) * p)| ≤
      10*K^2*ε i*ε j *
        functional P a t ψ ((e i).term (w i) * (e j).term (w j) * absCoeff p) := by
  apply Endpoints.pair_estimate a t (h.support i) (h.support j)
  intro B
  have h₀ : 0 ≤ 10*K^2*ε i*ε j *
      (e j).transfer (w j) ((e i).transfer (w i) ψ) B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (h.scale i)) (h.scale j))
      ((e j).transfer_nonneg (h.weights j) ((e i).transfer_nonneg (h.weights i) h.positive) B)
  by_cases hi : ∃ s, c i s ≠ 0
  · by_cases hj : ∃ u, c j u ≠ 0
    · exact Endpoints.transfer_bound_on_support (h.weights i) (h.weights j) h.positive
        (h.scale i) (h.scale j) (h.localBound i j hi hj B)
    · push Not at hj
      simpa only [Endpoints.transfer, hj, zero_mul, sum_const_zero, abs_zero] using h₀
  · push Not at hi
    have hz : (e i).transfer (c i) χ = fun _ ↦ 0 := by
      funext B'
      simp [Endpoints.transfer, hi]
    rw [hz]
    simpa only [Endpoints.transfer, compensate, mul_zero, sum_const_zero, abs_zero] using h₀

/-- Equation (C.8) on any finite graph, simultaneously for all kernels. -/
theorem SwitchBounds.quadratic (h : SwitchBounds P e c w χ ψ K ε)
    (a t : I → ℕ) (R : E → E → MvPolynomial I ℝ) :
    |functional P a t χ (∑ i, ∑ j, (e i).term (c i) * (e j).term (c j) * R i j)| ≤
      10*K^2 * functional P a t ψ (∑ i, ∑ j, C (ε i * ε j) *
        ((e i).term (w i) * (e j).term (w j) * absCoeff (R i j))) := by
  simp only [map_sum,mul_sum,functional_C_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  exact (h.pair a t i j (R i j)).trans_eq (by ring)

end NHBandPoisson.RevisedOpen
