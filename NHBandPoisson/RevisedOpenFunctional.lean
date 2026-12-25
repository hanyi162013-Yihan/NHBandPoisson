module

public import NHBandPoisson.RevisedOpenCompensation
public import NHBandPoisson.RevisedOpenCofactor

/-! Linear forms for smooth and sharp table cutoffs. The transfer operator
on the cutoff is the transpose of multiplication by an endpoint mark. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open NHBandPoisson.RevisedRing NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [DecidableEq I] [Fintype I]
  {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ} {χ ψ : Table I → ℝ}

def mass (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (χ : Table I → ℝ)
    (d : I →₀ ℕ) : ℝ :=
  ∑ B ∈ monomialTables P a t d, tableWeight B * χ B

def functional (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (χ : Table I → ℝ) :
    MvPolynomial I ℝ →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun d : I →₀ ℕ ↦
    (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).symm (mass P a t χ d))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem on_monomial (d : I →₀ ℕ) (x : ℝ) :
    functional P a t χ (monomial d x) = x * mass P a t χ d :=
  sum_monomial_eq <| map_zero _

theorem functional_nonneg (hc : ∀ B, 0 ≤ χ B) {p : MvPolynomial I ℝ}
    (hp : Nonneg p) : 0 ≤ functional P a t χ p := by
  rw [p.as_sum, map_sum]
  apply sum_nonneg
  intro d _
  rw [on_monomial]
  exact mul_nonneg (hp _) (sum_nonneg fun B _ ↦ mul_nonneg (tableWeight_pos _).le (hc B))

theorem functional_abs_bound (p : MvPolynomial I ℝ) {r : ℝ}
    (h : ∀ B, |χ B| ≤ r * ψ B) :
    |functional P a t χ p| ≤ r * functional P a t ψ (absCoeff p) := by
  have he : absCoeff p = ∑ d ∈ p.support, monomial d |p.coeff d| := rfl
  rw [he, map_sum, mul_sum]
  conv_lhs => rw [p.as_sum, map_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  rw [on_monomial,on_monomial,abs_mul,mul_left_comm r]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold mass
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro B _
  rw [abs_mul, abs_of_pos (tableWeight_pos _), mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (h B) (tableWeight_pos _).le

def sharp (P : I → I → Prop) [DecidableRel P] (m : ℝ) (u : I → ℝ)
    (B : Table I) : ℝ :=
  if ∀ i j, P i j → |(B i j:ℝ) - m| ≤ u j then 1 else 0

theorem functional_sharp (m : ℝ) (u : I → ℝ) :
    functional P a t (sharp P m u) = tableFunctional P a t m u := by
  have he : mass P a t (sharp P m u) = tableMass P a t m u := by
    funext d
    unfold mass tableMass monomialTables
    split
    · simp [sum_filter, sharp]
    · simp
  unfold functional tableFunctional
  rw [he]

/-- A term with two possible locations for its mark and a common
compensating column. This also accommodates a single active endpoint. -/
structure Endpoints (I : Type*) where
  site : Bool → I
  col : I

namespace Endpoints

variable {E F : Endpoints I}

def supported (E : Endpoints I) (P : I → I → Prop) : Prop :=
  ∀ s, P (E.site s) E.col

def term (E : Endpoints I) (c : Bool → ℝ) : MvPolynomial I ℝ :=
  ∑ s, C (c s) * X (E.site s)

def transfer (E : Endpoints I) (c : Bool → ℝ) (χ : Table I → ℝ) (B : Table I) : ℝ :=
  ∑ s, c s * compensate (E.site s) E.col χ B

theorem transfer_one (a t : I → ℕ) (he : E.supported P) (c : Bool → ℝ)
    (χ : Table I → ℝ) (p : MvPolynomial I ℝ) :
    functional P a t χ (E.term c * p) =
      functional P a (extraColumn t E.col) (E.transfer c χ) p := by
  rw [p.as_sum, Finset.mul_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro d _
  rw [on_monomial]
  unfold term
  rw [sum_mul, map_sum]
  conv_rhs =>
    unfold mass transfer
    simp only [mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [mul_comm _ (monomial d _), X, C_mul_monomial, monomial_mul_monomial, on_monomial,
    mul_one, mass, compensate_sum (he s), mul_sum]
  apply sum_congr rfl
  intro B _
  ring

theorem transfer_two (a t : I → ℕ) (he : E.supported P) (hf : F.supported P)
    (c d : Bool → ℝ) (χ : Table I → ℝ) (p : MvPolynomial I ℝ) :
    functional P a t χ (E.term c * F.term d * p) =
      functional P a (extraColumn (extraColumn t E.col) F.col)
        (F.transfer d (E.transfer c χ)) p := by
  rw [mul_assoc, transfer_one a t he, transfer_one _ _ hf]

theorem pair_estimate (a t : I → ℕ) (he : E.supported P) (hf : F.supported P)
    {c d w v : Bool → ℝ} {r : ℝ} (p : MvPolynomial I ℝ)
    (h : ∀ B, |F.transfer d (E.transfer c χ) B| ≤
      r * F.transfer v (E.transfer w ψ) B) :
    |functional P a t χ (E.term c * F.term d * p)| ≤
      r * functional P a t ψ (E.term w * F.term v * absCoeff p) := by
  rw [transfer_two a t he hf, transfer_two a t he hf]
  exact functional_abs_bound p h

end Endpoints
end NHBandPoisson.RevisedOpen
