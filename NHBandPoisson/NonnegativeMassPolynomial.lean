module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Nonnegative-coefficient multivariate polynomial representations,
with closure under the finite operations used in the Jacobian expansion. -/

@[expose] public section

open scoped BigOperators ContDiff

namespace NHBandPoisson

def HasNonnegativeMassPolynomial {E I : Type*} (μ : E → I → ℝ) (f : E → ℝ) : Prop :=
  ∃ P : MvPolynomial I ℝ, (∀ m, 0 ≤ P.coeff m) ∧ ∀ x, MvPolynomial.eval (μ x) P = f x

namespace HasNonnegativeMassPolynomial

variable {E I : Type*} {μ : E → I → ℝ} {f g : E → ℝ}

theorem const {c : ℝ} (hc : 0≤c) :
    HasNonnegativeMassPolynomial μ (fun _ ↦ c) := by
  classical
  refine ⟨MvPolynomial.C c,?_,fun x ↦ MvPolynomial.eval_C c⟩
  intro m
  rw [MvPolynomial.coeff_C]
  split <;> first | exact hc | exact le_rfl

theorem coordinate (i : I) : HasNonnegativeMassPolynomial μ (fun x ↦ μ x i) := by
  classical
  refine ⟨MvPolynomial.X i,?_,fun x ↦ MvPolynomial.eval_X i⟩
  intro m
  rw [MvPolynomial.coeff_X]
  split <;> positivity

theorem add (hf : HasNonnegativeMassPolynomial μ f) (hg : HasNonnegativeMassPolynomial μ g) :
    HasNonnegativeMassPolynomial μ (fun x ↦ f x+g x) := by
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  refine ⟨P+Q,fun m ↦ ?_,fun x ↦ ?_⟩
  · simpa using add_nonneg (hP m) (hQ m)
  · rw [map_add,hf,hg]

theorem mul (hf : HasNonnegativeMassPolynomial μ f) (hg : HasNonnegativeMassPolynomial μ g) :
    HasNonnegativeMassPolynomial μ (fun x ↦ f x*g x) := by
  classical
  obtain ⟨P,hP,hf⟩ := hf
  obtain ⟨Q,hQ,hg⟩ := hg
  refine ⟨P*Q,fun m ↦ ?_,fun x ↦ ?_⟩
  · rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hP s.1) (hQ s.2)
  · rw [map_mul,hf,hg]

theorem sum {J : Type*} (s : Finset J) (F : J → E → ℝ)
    (hF : ∀ j∈s, HasNonnegativeMassPolynomial μ (F j)) :
    HasNonnegativeMassPolynomial μ (fun x ↦ ∑ j∈s,F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) (le_refl (0:ℝ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

theorem prod {J : Type*} (s : Finset J) (F : J → E → ℝ)
    (hF : ∀ j∈s, HasNonnegativeMassPolynomial μ (F j)) :
    HasNonnegativeMassPolynomial μ (fun x ↦ ∏ j∈s,F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) (zero_le_one : (0:ℝ)≤1)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

theorem pow (hf : HasNonnegativeMassPolynomial μ f) (d : ℕ) :
    HasNonnegativeMassPolynomial μ (fun x ↦ f x^d) := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    prod (Finset.univ : Finset (Fin d)) (fun _ ↦ f) (fun _ _ ↦ hf)

theorem nonneg (hf : HasNonnegativeMassPolynomial μ f) (x : E) (hμ : ∀ i,0≤μ x i) :
    0≤f x := by
  obtain ⟨P,hP,h⟩ := hf
  rw [← h,MvPolynomial.eval_eq]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP m)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hμ i) _)

theorem comp {Y : Type*} (hf : HasNonnegativeMassPolynomial μ f) (T : Y → E) :
    HasNonnegativeMassPolynomial (μ ∘ T) (f ∘ T) := by
  obtain ⟨P,hP,h⟩ := hf
  exact ⟨P,hP,fun y ↦ h (T y)⟩

theorem contDiff {μ : ℝ → I → ℝ} {f : ℝ → ℝ} {d : ℕ∞ω}
    (hf : HasNonnegativeMassPolynomial μ f) (hμ : ∀ i,ContDiff ℝ d (fun x ↦ μ x i)) :
    ContDiff ℝ d f := by
  obtain ⟨P,_,hP⟩ := hf
  have h : ∀ Q : MvPolynomial I ℝ, ContDiff ℝ d (fun x ↦ MvPolynomial.eval (μ x) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
    | mul_X P i hP => simp only [map_mul,MvPolynomial.eval_X]; exact hP.mul (hμ i)
  rw [← funext hP]
  exact h P

end HasNonnegativeMassPolynomial

end NHBandPoisson
