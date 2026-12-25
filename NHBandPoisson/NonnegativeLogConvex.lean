module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Multiplicative midpoint convexity, allowing the zero terms of a polynomial. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- A nonnegative function satisfies the multiplicative midpoint inequality
if its square at the midpoint is bounded by its product at the endpoints. -/
def NonnegativeMidpointLogConvex {E : Type*} [AddCommGroup E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x h, f x ^ 2 ≤ f (x + h) * f (x - h)

namespace NonnegativeMidpointLogConvex

variable {E : Type*} [AddCommGroup E] {f g : E → ℝ}

theorem const {c : ℝ} (hc : 0 ≤ c) : NonnegativeMidpointLogConvex (fun _ : E ↦ c) :=
  ⟨fun _ ↦ hc, fun _ _ ↦ le_of_eq (pow_two c)⟩

theorem mul (hf : NonnegativeMidpointLogConvex f) (hg : NonnegativeMidpointLogConvex g) :
    NonnegativeMidpointLogConvex (fun x ↦ f x * g x) := by
  constructor
  · exact fun x ↦ mul_nonneg (hf.1 x) (hg.1 x)
  · intro x h
    rw [mul_pow]
    calc
      _ ≤ (f (x + h) * f (x - h)) * (g (x + h) * g (x - h)) :=
        mul_le_mul (hf.2 x h) (hg.2 x h) (sq_nonneg _) (mul_nonneg (hf.1 _) (hf.1 _))
      _ = _ := by ring

/-- Finite products preserve multiplicative midpoint convexity. -/
theorem prod {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, NonnegativeMidpointLogConvex (f i)) :
    NonnegativeMidpointLogConvex (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) zero_le_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem pow (hf : NonnegativeMidpointLogConvex f) (k : ℕ) :
    NonnegativeMidpointLogConvex (fun x ↦ f x ^ k) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    prod (Finset.univ : Finset (Fin k)) (fun _ ↦ f) (fun _ _ ↦ hf)

/-- Finite sums preserve multiplicative midpoint convexity by Cauchy--Schwarz. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, NonnegativeMidpointLogConvex (f i)) :
    NonnegativeMidpointLogConvex (fun x ↦ ∑ i ∈ s, f i x) := by
  constructor
  · exact fun x ↦ Finset.sum_nonneg fun i hi ↦ (hf i hi).1 x
  · intro x h
    let a (i : ι) := Real.sqrt (f i (x + h))
    let b (i : ι) := Real.sqrt (f i (x - h))
    have hp (i : ι) (hi : i ∈ s) : f i x ≤ a i * b i := by
      apply (sq_le_sq₀ ((hf i hi).1 x) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt ((hf i hi).1 _), Real.sq_sqrt ((hf i hi).1 _)]
      exact (hf i hi).2 x h
    calc
      _ ≤ (∑ i ∈ s, a i * b i) ^ 2 :=
        (sq_le_sq₀ (Finset.sum_nonneg (fun i hi ↦ (hf i hi).1 x))
          (Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mpr
          (Finset.sum_le_sum hp)
      _ ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq s a b
      _ = _ := by
        congr 1
        · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt ((hf i hi).1 _)
        · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt ((hf i hi).1 _)

theorem log_midpoint_le (hf : NonnegativeMidpointLogConvex f) (hpos : ∀ x, 0 < f x)
    (x h : E) : 2 * Real.log (f x) ≤ Real.log (f (x + h)) + Real.log (f (x - h)) := by
  have H := Real.log_le_log (sq_pos_of_pos (hpos x)) (hf.2 x h)
  rwa [Real.log_pow, Real.log_mul (hpos _).ne' (hpos _).ne'] at H

end NonnegativeMidpointLogConvex

end NHBandPoisson
