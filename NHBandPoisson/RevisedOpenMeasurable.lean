module

public import NHBandPoisson.RevisedOpenDomination
public import Mathlib.Data.Finsupp.Encodable

/-! Coefficientwise measurability of polynomial families, and
measurability of the table functional with variable row margins. -/

@[expose] public noncomputable section

open Finset MeasureTheory MvPolynomial
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {I Ω J : Type*} [MeasurableSpace Ω]

def MeasPoly (p : Ω → MvPolynomial I ℝ) : Prop :=
  ∀ d, Measurable (fun ω ↦ (p ω).coeff d)

namespace MeasPoly

variable {p q : Ω → MvPolynomial I ℝ}

theorem const (p : MvPolynomial I ℝ) : MeasPoly (fun _ : Ω ↦ p) := fun _ ↦ measurable_const

theorem scalar {f : Ω → ℝ} (hf : Measurable f) : MeasPoly (I := I) (fun ω ↦ C (f ω)) := by
  classical
  intro d
  simp only [coeff_C]
  split <;> first | exact hf | exact measurable_const

theorem mul (hp : MeasPoly p) (hq : MeasPoly q) : MeasPoly (fun ω ↦ p ω * q ω) := by
  classical
  intro d
  simp only [coeff_mul]
  exact measurable_fun_sum _ (fun s _ ↦ (hp _).mul (hq _))

theorem add (hp : MeasPoly p) (hq : MeasPoly q) : MeasPoly (fun ω ↦ p ω + q ω) := by
  intro d
  simpa using! (hp d).add (hq d)

theorem sub (hp : MeasPoly p) (hq : MeasPoly q) : MeasPoly (fun ω ↦ p ω - q ω) := by
  intro d
  simpa using! (hp d).sub (hq d)

theorem sum {s : Finset J} {f : Ω → J → MvPolynomial I ℝ}
    (h : ∀ i ∈ s, MeasPoly (fun ω ↦ f ω i)) : MeasPoly (fun ω ↦ ∑ i ∈ s, f ω i) := by
  intro d
  simp only [coeff_sum]
  exact measurable_fun_sum _ (fun i hi ↦ h i hi d)

theorem prod {s : Finset J} {f : Ω → J → MvPolynomial I ℝ}
    (h : ∀ i ∈ s, MeasPoly (fun ω ↦ f ω i)) : MeasPoly (fun ω ↦ ∏ i ∈ s, f ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact const _
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih (fun j hj ↦ h _ (mem_insert_of_mem hj)))

variable [Fintype J] [DecidableEq J]

theorem det {M : Ω → Matrix J J (MvPolynomial I ℝ)}
    (h : ∀ i j, MeasPoly (fun ω ↦ M ω i j)) : MeasPoly (fun ω ↦ (M ω).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply sum
  intro σ _
  exact (const _).mul (prod (fun i _ ↦ h _ _))

theorem adj {M : Ω → Matrix J J (MvPolynomial I ℝ)}
    (h : ∀ i j, MeasPoly (fun ω ↦ M ω i j)) (i j : J) :
    MeasPoly (fun ω ↦ (M ω).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases hk : k = j
  · simp only [hk,Matrix.updateRow_self]
    exact const _
  · simp only [Matrix.updateRow_ne hk]
    exact h _ _

end MeasPoly

variable [Fintype I] [DecidableEq I]

theorem measurable_mass (P : I → I → Prop) [DecidableRel P]
    {a t : Ω → I → ℕ} {χ : Ω → Table I → ℝ}
    (ha : Measurable a) (ht : Measurable t) (hχ : ∀ B, Measurable (fun ω ↦ χ ω B))
    (d : I →₀ ℕ) :
    Measurable (fun ω ↦ mass P (a ω) (t ω) (χ ω) d) := by
  have he (ω) : mass P (a ω) (t ω) (χ ω) d =
      ∑' B : Table I, if B ∈ monomialTables P (a ω) (t ω) d then
        tableWeight B * χ ω B else 0 := by
    rw [tsum_eq_sum (s := monomialTables P (a ω) (t ω) d)
      (fun b hb ↦ ite_eq_right hb)]
    exact sum_congr rfl (fun b hb ↦ (ite_eq_left hb).symm)
  simp_rw [he]
  apply Measurable.tsum
  intro B
  apply Measurable.ite _ (measurable_const.mul (hχ B)) measurable_const
  let S : Set ((I → ℕ) × (I → ℕ)) := {p | B ∈ monomialTables P p.1 p.2 d}
  exact (ha.prodMk ht) (Set.to_countable S).measurableSet

theorem measurable_functional (P : I → I → Prop) [DecidableRel P]
    {a t : Ω → I → ℕ} {χ : Ω → Table I → ℝ} {p : Ω → MvPolynomial I ℝ}
    (ha : Measurable a) (ht : Measurable t) (hχ : ∀ B, Measurable (fun ω ↦ χ ω B))
    (hp : MeasPoly p) :
    Measurable (fun ω ↦ functional P (a ω) (t ω) (χ ω) (p ω)) := by
  have he (ω) : functional P (a ω) (t ω) (χ ω) (p ω) =
      ∑' d, (p ω).coeff d * mass P (a ω) (t ω) (χ ω) d := by
    rw [tsum_eq_sum (s := (p ω).support) (fun d hd ↦ by
      rw [notMem_support_iff.mp hd,zero_mul])]
    conv_lhs => rw [(p ω).as_sum, map_sum]
    exact sum_congr rfl (fun d _ ↦ on_monomial _ _)
  simp_rw [he]
  exact Measurable.tsum fun d ↦ (hp d).mul (measurable_mass P ha ht hχ d)

end NHBandPoisson.RevisedOpen
