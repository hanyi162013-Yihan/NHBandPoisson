module

public import NHBandPoisson.GinibreRadialMonomial
public import Mathlib.LinearAlgebra.Lagrange

/-! A bounded tensor grid interpolates the radial entry polynomials on each site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Polynomial Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k p : ℕ}

local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "E" => Fin k × Fin k
local notation "T" => Fin (p+1)

def crossoverRadialGridNode (t : E → T) : M := fun i j ↦ (t (i,j)).val

def crossoverRadialGridBasis (t : E → T) (A : M) : ℂ :=
  ∏ x : E, ∏ j ∈ Finset.univ.erase (t x),
    (((t x).val:ℂ)-(j.val:ℂ))⁻¹ * (A x.1 x.2-(j.val:ℂ))

theorem norm_crossoverRadialGridNode_le (t : E → T) :
    ‖crossoverRadialGridNode t‖ ≤ (p:ℝ) := by
  apply (Matrix.norm_le_iff (Nat.cast_nonneg _)).mpr
  intro i j
  change ‖((t (i,j)).val:ℂ)‖ ≤ (p:ℝ)
  rw [Complex.norm_natCast]
  exact_mod_cast Nat.le_of_lt_succ (t (i,j)).isLt

theorem differentiable_crossoverRadialGridBasis (t : E → T) :
    Differentiable ℂ (crossoverRadialGridBasis t) := by
  let f (x : E) (A : M) := ∏ j ∈ Finset.univ.erase (t x),
    (((t x).val:ℂ)-(j.val:ℂ))⁻¹ * (A x.1 x.2-(j.val:ℂ))
  have hFactor (x : E) (s : Finset T) :
      Differentiable ℂ (fun A : M ↦ ∏ j ∈ s,
        (((t x).val:ℂ)-(j.val:ℂ))⁻¹ * (A x.1 x.2-(j.val:ℂ))) := by
    have h : Differentiable ℂ (fun A : M ↦ A x.1 x.2) :=
      (differentiable_apply (𝕜:=ℂ) (F':=fun _ : Fin k ↦ ℂ) x.2).comp
        (show Differentiable ℂ (fun A : M ↦ A x.1) from differentiable_apply x.1)
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (show Differentiable ℂ (fun _ : M ↦ (1:ℂ)) from differentiable_const _)
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact ((h.sub_const (j.val:ℂ)).const_mul (((t x).val:ℂ)-(j.val:ℂ))⁻¹).fun_mul ih
  have hProd (s : Finset E) : Differentiable ℂ (fun A : M ↦ ∏ x ∈ s,f x A) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (show Differentiable ℂ (fun _ : M ↦ (1:ℂ)) from differentiable_const _)
    | insert x s hx ih =>
      simp only [Finset.prod_insert hx]
      exact (hFactor x _).fun_mul ih
  exact hProd Finset.univ

theorem exists_norm_crossoverRadialGridBasis_le :
    ∃ C : ℝ, 0<C ∧ ∀ (t : E → T) (A : M),
      ‖crossoverRadialGridBasis t A‖ ≤ C*(1+‖A‖)^(k*k*p) := by
  classical
  let b (t : E → T) := ∏ x : E, ∏ j ∈ Finset.univ.erase (t x),
    ‖(((t x).val:ℂ)-(j.val:ℂ))⁻¹‖ * (1+(j.val:ℝ))
  have hb (t : E → T) : 0≤b t := by unfold b; positivity
  refine ⟨1+∑ t : E → T,b t,by positivity,fun t A ↦ ?_⟩
  simp only [crossoverRadialGridBasis,norm_prod,norm_mul]
  calc
    _ ≤ ∏ x : E, ∏ j ∈ Finset.univ.erase (t x),
        (‖(((t x).val:ℂ)-(j.val:ℂ))⁻¹‖ * (1+(j.val:ℝ)))*(1+‖A‖) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro x _
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro j _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h := (norm_sub_le (A x.1 x.2) (j.val:ℂ)).trans
        (add_le_add_left (Matrix.norm_entry_le_entrywise_sup_norm A) _)
      rw [Complex.norm_natCast] at h
      nlinarith only [h,mul_nonneg (Nat.cast_nonneg j.val : (0:ℝ)≤j.val) (norm_nonneg A)]
    _ = b t*(1+‖A‖)^(k*k*p) := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem
        (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,
        Fintype.card_prod,← pow_mul,b,mul_comm p (k*k)]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun u _ ↦ hb u)
      (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

theorem crossoverRadialGridBasis_interpolates_entryPowers (m : E → T) (A : M) :
    (∏ x : E,A x.1 x.2^(m x).val) =
      ∑ t : E→T,crossoverRadialGridBasis t A *
        (∏ x : E,(crossoverRadialGridNode t) x.1 x.2^(m x).val) := by
  classical
  let w (j : T) : ℂ := j.val
  have hw : Function.Injective w := fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hPow (x : E) :
      A x.1 x.2^(m x).val = ∑ i : T,
        ((∏ j ∈ Finset.univ.erase i,(w i-w j)⁻¹*(A x.1 x.2-w j)) * (w i)^(m x).val) := by
    let P : ℂ[X] := Polynomial.X^(m x).val
    have hD : P.degree < (Finset.univ : Finset T).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      have hNat : P.natDegree < p+1 := by simpa [P] using (m x).isLt
      exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hNat)
    have h := congrArg (Polynomial.eval (A x.1 x.2)) (Lagrange.eq_interpolate hw.injOn hD)
    simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,P,Polynomial.eval_pow,Polynomial.eval_X,Lagrange.basis,
      Lagrange.basisDivisor,Polynomial.eval_prod,Polynomial.eval_sub] at h
    exact h.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  calc
    _ = ∏ x : E,∑ i : T,((∏ j ∈ Finset.univ.erase i,(w i-w j)⁻¹*(A x.1 x.2-w j)) *
      (w i)^(m x).val) := Finset.prod_congr rfl fun x _ ↦ hPow x
    _ = _ := by rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib,crossoverRadialGridBasis,
      crossoverRadialGridNode,w]

theorem ginibreRadialMonomial_eq_entryPowers (a : Fin p → Option E) (A : M) :
    ginibreRadialMonomial a A =
      ∏ x : E,A x.1 x.2^((Finset.univ.filter fun i : Fin p ↦ a i=some x).card) := by
  classical
  have h := Finset.prod_fiberwise (s:=Finset.univ) (g:=a)
    (f:=fun i : Fin p ↦ (a i).elim 1 (fun x ↦ A x.1 x.2))
  rw [Fintype.prod_option] at h
  have hn : (∏ i ∈ Finset.univ.filter fun i : Fin p ↦ a i=none,
      (a i).elim 1 (fun x ↦ A x.1 x.2)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; rfl
  rw [hn,one_mul] at h
  unfold ginibreRadialMonomial
  refine h.symm.trans (Finset.prod_congr rfl fun x _ ↦ ?_)
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; rfl

theorem crossoverRadialGridBasis_interpolates_monomial (a : Fin p → Option E) (A : M) :
    ginibreRadialMonomial a A =
      ∑ t : E→T,crossoverRadialGridBasis t A * ginibreRadialMonomial a (crossoverRadialGridNode t) := by
  classical
  let m (x : E) : T := ⟨(Finset.univ.filter fun i : Fin p ↦ a i=some x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩
  simp only [ginibreRadialMonomial_eq_entryPowers]
  exact crossoverRadialGridBasis_interpolates_entryPowers m A

end NHBandPoisson
