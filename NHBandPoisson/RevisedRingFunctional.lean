module

public import NHBandPoisson.RevisedRingAverage
public import NHBandPoisson.RevisedOpenAdjugate

/-! Appendix C.5–C.6. The positive linear functional of a fixed forced
count vector, with explicit support restriction, row and column margins.
This lifts endpoint averaging from a single table sum to the entire polynomial. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ} {m : ℝ} {w : I → ℝ}

/-- Table mass of a fixed monomial. An excessive demand is infeasible,
even if truncated natural subtraction would give a zero residual. -/
def tableMass (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (m : ℝ) (w : I → ℝ)
    (d : I →₀ ℕ) : ℝ :=
  if ∀ i, d i ≤ a i then
    ∑ B ∈ (canonicalSupportedTables (fun i ↦ a i - d i) t P).filter
      (fun b ↦ ∀ u v, P u v → |(b u v : ℝ) - m| ≤ w v), tableWeight B
  else 0

theorem tableMass_nonneg (d : I →₀ ℕ) : 0 ≤ tableMass P a t m w d := by
  unfold tableMass
  split
  · exact sum_nonneg fun _ _ ↦ (tableWeight_pos _).le
  · exact le_rfl

theorem tableMass_mark {d : I →₀ ℕ} (hd : ∀ i, d i ≤ a i) (i : I) :
    tableMass P a t m w (d + Finsupp.single i 1) =
      endpointSum P (fun v ↦ a v - d v) t m w i := by
  have he : (∀ v, (d + Finsupp.single i 1 : I →₀ ℕ) v ≤ a v) ↔ 0 < a i - d i := by
    constructor
    · intro h
      have h := h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    · intro h v
      by_cases hv : v=i
      · subst v
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · simpa [Finsupp.single_eq_of_ne hv] using hd v
  have hrow : (fun v ↦ a v - (d + Finsupp.single i 1 : I →₀ ℕ) v) =
      (fun v ↦ a v - d v - if v=i then 1 else 0) := by
    funext v
    by_cases hv : v=i
    · subst v
      simp [Nat.sub_sub]
    · simp [Finsupp.single_eq_of_ne hv, hv]
  unfold tableMass endpointSum cutTables markedTables
  simp only [he, hrow]
  split <;> simp

theorem tableMass_mark_zero {d : I →₀ ℕ} (hd : ¬ ∀ i, d i ≤ a i) (i : I) :
    tableMass P a t m w (d + Finsupp.single i 1) = 0 := by
  unfold tableMass
  refine ite_eq_right fun h ↦ hd fun v ↦ ?_
  exact (Nat.le_add_right _ _).trans (h v)

/-- At fixed masses and forced counts, this is the coefficient extraction
in (C.5) with a sharp table cutoff. The factors independent of the polynomial
may be put back after applying the comparison. -/
def tableFunctional (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ)
    (m : ℝ) (w : I → ℝ) : MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun d : I →₀ ℕ ↦
    (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm (tableMass P a t m w d))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem tableFunctional_monomial (d : I →₀ ℕ) (x : ℝ) :
    tableFunctional P a t m w (monomial d x) = x * tableMass P a t m w d :=
  sum_monomial_eq <| map_zero _

theorem tableFunctional_nonneg {f : MvPolynomial I ℝ} (hf : ColumnPoly.Nonneg f) :
    0 ≤ tableFunctional P a t m w f := by
  rw [f.as_sum, map_sum]
  refine sum_nonneg fun d _ ↦ ?_
  rw [tableFunctional_monomial]
  exact mul_nonneg (hf _) (tableMass_nonneg d)

theorem tableFunctional_mono {f g : MvPolynomial I ℝ} (hf : ColumnPoly.Le f g) :
    tableFunctional P a t m w f ≤ tableFunctional P a t m w g := by
  rw [← sub_nonneg, ← map_sub]
  apply tableFunctional_nonneg
  intro d
  rw [coeff_sub]
  exact sub_nonneg.mpr (hf d)

/-- The variable wᵢ = Sᵢ tᵢ of Appendix C. -/
def weightedVar (S : I → ℝ) (i : I) : MvPolynomial I ℝ := C (S i) * X i

theorem tableFunctional_monomial_weightedVar (S : I → ℝ) (d : I →₀ ℕ) (x : ℝ) (i : I) :
    tableFunctional P a t m w (monomial d x * weightedVar S i) =
      x * (S i * tableMass P a t m w (d + Finsupp.single i 1)) := by
  rw [weightedVar, X, C_mul_monomial, monomial_mul_monomial, tableFunctional_monomial,
    mul_one, mul_assoc]

variable {n : ℕ} [NeZero n] {η K : ℝ} {S u : Fin n → ℝ}

theorem tableMass_average (a t : Fin n → ℕ) (d : Fin n →₀ ℕ) (i : Fin n)
    (hη : 0 < η) (hK : 0 ≤ K) (hn : η⁻¹ ≤ (n:ℝ))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+K*η) * S (i+1) * (m-u i)) :
    S i * tableMass Adjacent a t m u (d + Finsupp.single i 1) ≤
      η * Real.exp K * ∑ v, S v * tableMass Adjacent a t m
        (fun x ↦ u x + 1) (d + Finsupp.single v 1) := by
  by_cases hd : ∀ v, d v ≤ a v
  · simp_rw [tableMass_mark hd]
    exact ring_endpoint_average _ _ i hη hK hn hS hm hr
  · simp [tableMass_mark_zero hd]

/-- Averaging one endpoint of any polynomial with nonnegative coefficients.
The input and output table cutoffs differ by just one count. -/
theorem tableFunctional_average (a t : Fin n → ℕ) (i : Fin n)
    (hη : 0 < η) (hK : 0 ≤ K) (hn : η⁻¹ ≤ (n:ℝ))
    (hS : ∀ i, 0 ≤ S i) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+K*η) * S (i+1) * (m-u i))
    {f : MvPolynomial (Fin n) ℝ} (hf : ColumnPoly.Nonneg f) :
    tableFunctional Adjacent a t m u (f * weightedVar S i) ≤
      η * Real.exp K * tableFunctional Adjacent a t m (fun x ↦ u x + 1)
        (f * ∑ v, weightedVar S v) := by
  rw [f.as_sum, sum_mul, sum_mul, map_sum, map_sum, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [tableFunctional_monomial_weightedVar, mul_sum, map_sum]
  simp_rw [tableFunctional_monomial_weightedVar]
  rw [← mul_sum, mul_left_comm (η * Real.exp K)]
  exact mul_le_mul_of_nonneg_left (tableMass_average a t d i hη hK hn hS hm hr) (hf _)

end NHBandPoisson.RevisedRing
