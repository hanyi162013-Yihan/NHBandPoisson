module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A bounded sequence with summable positive weights gives a
positive definite linear functional on real polynomials. -/

@[expose] public noncomputable section

open Filter Function Polynomial Set

namespace NHBandPoisson

theorem summable_weighted_polynomial_eval {x w : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ k, x k ∈ Icc a b) (hw : Summable w) (p : ℝ[X]) :
    Summable (fun k ↦ w k*p.eval (x k)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  apply (hw.abs.mul_right B).of_norm_bounded
  intro k
  rw [norm_mul,Real.norm_eq_abs (w k)]
  exact mul_le_mul_of_nonneg_left (hB (x k) (hx k)) (abs_nonneg _)

def weightedPolynomialMoment {x w : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ k, x k ∈ Icc a b) (hw : Summable w) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑' k, w k*p.eval (x k)
  map_add' p q := by
    simp only [eval_add,mul_add]
    exact (summable_weighted_polynomial_eval hx hw p).tsum_add (summable_weighted_polynomial_eval hx hw q)
  map_smul' c p := by
    simp only [RingHom.id_apply,eval_smul,smul_eq_mul,mul_left_comm (w _) c,tsum_mul_left]

theorem weightedPolynomialMoment_apply {x w : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ k, x k ∈ Icc a b) (hw : Summable w) (p : ℝ[X]) :
    weightedPolynomialMoment hx hw p = ∑' k, w k*p.eval (x k) :=
  rfl

theorem exists_polynomial_eval_ne_zero_of_injective {x : ℕ → ℝ} (hx : Injective x)
    {p : ℝ[X]} (hp : p ≠ 0) : ∃ k, p.eval (x k) ≠ 0 := by
  by_contra! h
  have hRoots := finite_setOfPred_isRoot hp
  have hSub : range x ⊆ {y | IsRoot p y} := by
    rintro _ ⟨k,rfl⟩
    exact h k
  exact (Set.infinite_range_of_injective hx) (hRoots.subset hSub)

theorem weightedPolynomialMoment_pos_of_nonneg {x w : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ k, x k ∈ Icc a b) (hw : Summable w) (hInj : Injective x) (hw₀ : ∀ k, 0 < w k)
    {p : ℝ[X]} (hp : p ≠ 0) (hP : ∀ k, 0 ≤ p.eval (x k)) :
    0 < weightedPolynomialMoment hx hw p := by
  obtain ⟨k,hk⟩ := exists_polynomial_eval_ne_zero_of_injective hInj hp
  rw [weightedPolynomialMoment_apply]
  exact (summable_weighted_polynomial_eval hx hw p).tsum_pos
    (fun i ↦ mul_nonneg (hw₀ i).le (hP i)) k (mul_pos (hw₀ k) (lt_of_le_of_ne (hP k) hk.symm))

theorem weightedPolynomialMoment_mul_self_pos {x w : ℕ → ℝ} {a b : ℝ}
    (hx : ∀ k, x k ∈ Icc a b) (hw : Summable w) (hInj : Injective x) (hw₀ : ∀ k, 0 < w k)
    {p : ℝ[X]} (hp : p ≠ 0) :
    0 < weightedPolynomialMoment hx hw (p*p) :=
  weightedPolynomialMoment_pos_of_nonneg hx hw hInj hw₀ (mul_ne_zero hp hp) fun k ↦
    by rw [eval_mul]; exact mul_self_nonneg _

end NHBandPoisson
