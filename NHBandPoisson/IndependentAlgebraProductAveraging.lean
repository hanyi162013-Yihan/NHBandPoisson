module

public import NHBandPoisson.CircularGaussianFiniteExponential
public import Mathlib.MeasureTheory.Integral.Pi

/-! Scalar coefficient extraction commutes with averaging ordered products of finite expansions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {A B X : Type*} [Ring A] [Algebra ℂ A] [Fintype B]

def orderedAlgebraProduct {n : ℕ} (a : Fin n → A) : A :=
  (List.ofFn a).prod

omit [Algebra ℂ A] in
theorem orderedAlgebraProduct_succ {n : ℕ} (a : Fin (n+1) → A) :
    orderedAlgebraProduct a = a 0 * orderedAlgebraProduct (a ∘ Fin.succ) := by
  simp only [orderedAlgebraProduct,List.ofFn_succ,List.prod_cons,Function.comp_def]

theorem orderedAlgebraProduct_sum_smul {n : ℕ} (c : Fin n → B → ℂ) (a : Fin n → B → A) :
    orderedAlgebraProduct (fun i ↦ ∑ j, c i j • a i j) =
      ∑ u : Fin n → B, (∏ i, c i (u i)) • orderedAlgebraProduct (fun i ↦ a i (u i)) := by
  classical
  induction n with
  | zero =>
    simp [orderedAlgebraProduct]
  | succ n ih =>
    let E := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ B) 0
    let F (u : Fin (n+1) → B) := (∏ i, c i (u i)) • orderedAlgebraProduct (fun i ↦ a i (u i))
    have hE (p : B × (Fin n → B)) : E p = Fin.cons p.1 p.2 := Fin.insertNth_zero' _ _
    change _ = ∑ u, F u
    rw [← E.sum_comp F,Fintype.sum_prod_type,orderedAlgebraProduct_succ]
    have hTail :
        orderedAlgebraProduct ((fun i ↦ ∑ j, c i j • a i j) ∘ Fin.succ) =
          ∑ u : Fin n → B, (∏ i, c i.succ (u i)) • orderedAlgebraProduct (fun i ↦ a i.succ (u i)) :=
      ih (fun i ↦ c i.succ) (fun i ↦ a i.succ)
    rw [hTail,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [hE]
    unfold F
    rw [Fin.prod_univ_succ,orderedAlgebraProduct_succ,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      smul_smul]
    rfl

/-- For independent variables, each scalar expansion can be averaged before
multiplying the algebra elements, even in a noncommutative algebra. -/
theorem integral_orderedAlgebraProduct_sum_smul {n : ℕ} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → B → X → ℂ) (hf : ∀ i j, Integrable (f i j) (μ i))
    (a : Fin n → B → A) (ℓ : A →ₗ[ℂ] ℂ) :
    (∫ x : Fin n → X,
      ℓ (orderedAlgebraProduct (fun i ↦ ∑ j, f i j (x i) • a i j)) ∂Measure.pi μ) =
      ℓ (orderedAlgebraProduct (fun i ↦ ∑ j, (∫ x, f i j x ∂μ i) • a i j)) := by
  let g (u : Fin n → B) (x : Fin n → X) := ∏ i, f i (u i) (x i)
  let c (u : Fin n → B) := ℓ (orderedAlgebraProduct (fun i ↦ a i (u i)))
  have hg (u : Fin n → B) : Integrable (g u) (Measure.pi μ) :=
    Integrable.fintype_prod (fun i ↦ hf i (u i))
  simp_rw [orderedAlgebraProduct_sum_smul,map_sum,map_smul,smul_eq_mul]
  change (∫ x, ∑ u : Fin n → B, g u x * c u ∂Measure.pi μ) =
    ∑ u : Fin n → B, (∏ i, ∫ x, f i (u i) x ∂μ i) * c u
  rw [integral_finsetSum _ (fun u _ ↦ (hg u).mul_const _)]
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_mul_const]
  exact congrArg (fun t ↦ t*c u) (integral_fintype_prod_eq_prod (fun i ↦ f i (u i)))

end NHBandPoisson
