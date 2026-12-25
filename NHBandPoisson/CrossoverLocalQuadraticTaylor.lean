module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Compact control of the third derivative gives the uniform
second-order expansion of the local regular-chart coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace NHBandPoisson

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def crossoverLocalQuadraticTaylor (f : E → F) (x v : E) : F :=
  f x+fderiv ℝ f x v+(1/2:ℝ) • iteratedFDeriv ℝ 2 f x (fun _ ↦ v)

theorem exists_crossoverLocalQuadraticTaylor_error_le (f : E → F) (K : Set E)
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0≤C ∧ ∀ x v : E, (∀ t ∈ Icc (0:ℝ) 1, x+t • v ∈ K) →
      ‖f (x+v)-crossoverLocalQuadraticTaylor f x v‖≤C*‖v‖^3 := by
  have hCont : ContinuousOn (iteratedFDeriv ℝ 3 f) K := fun x hx ↦
    ((hf x hx).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hCont
  let D := max 0 C
  have hD : 0≤D := le_max_left _ _
  refine ⟨D,hD,?_⟩
  intro x v hx
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n:=2) (f:=f) (x:=x) (y:=v)
    (fun t ht ↦ hf _ (hx t ht))
  have hPoly :
      (∑ k ∈ Finset.range 3, ((k.factorial:ℕ):ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ v)) =
        crossoverLocalQuadraticTaylor f x v := by
    simp only [Finset.sum_range_succ,Finset.sum_range_one,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,inv_one,one_smul,iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply,
      crossoverLocalQuadraticTaylor]
    norm_num [Nat.factorial]
  rw [hTaylor,hPoly,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have hInt : ‖∫ t in (0:ℝ)..1, (1-t)^2 • iteratedFDeriv ℝ 3 f (x+t • v) (fun _ ↦ v)‖≤D*‖v‖^3 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (C:=D*‖v‖^3) (f:=fun t ↦ (1-t)^2 • iteratedFDeriv ℝ 3 f (x+t • v) (fun _ ↦ v)) ?_
    · simpa only [sub_zero,abs_one,mul_one] using h
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have hPow : (1-t)^2≤1 := by nlinarith only [ht'.1,ht'.2,mul_nonneg ht'.1 (sub_nonneg.mpr ht'.2)]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans ?_
    have hD₃ := (iteratedFDeriv ℝ 3 f (x+t • v)).le_opNorm (fun _ ↦ v)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hD₃
    exact hD₃.trans (mul_le_mul_of_nonneg_right ((hC _ (hx t ht')).trans (le_max_right _ _)) (by positivity))
  norm_num
  exact (mul_le_mul_of_nonneg_left hInt (by norm_num : 0≤(1:ℝ)/2)).trans
    (mul_le_of_le_one_left (by positivity) (by norm_num))

end NHBandPoisson
