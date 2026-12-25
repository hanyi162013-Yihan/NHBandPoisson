module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The negative quadratic form of the compact angular field and its exact change of increments. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def ginibreAngularQuadratic (q x y : ℝ) : ℝ :=
  -((2-q)/18)*(x^2+y^2) - ((1-2*q)/9)*x*y

theorem ginibreAngularQuadratic_eq_sumDiff (q x y : ℝ) :
    ginibreAngularQuadratic q x y =
      -((1-q)/12)*(x+y)^2 - ((1+q)/36)*(x-y)^2 := by
  unfold ginibreAngularQuadratic
  ring

/-- A uniform negative bound on the angular quadratic form for centers in a fixed bulk disk. -/
theorem ginibreAngularQuadratic_le (q qMax x y : ℝ) (hq : 0 ≤ q) (hMax : q ≤ qMax)
    (hBulk : qMax < 1) :
    ginibreAngularQuadratic q x y ≤ -((1-qMax)/18)*(x^2+y^2) := by
  rw [ginibreAngularQuadratic_eq_sumDiff]
  have h₁ : (1-qMax)/36 ≤ (1-q)/12 := by linarith
  have h₂ : (1-qMax)/36 ≤ (1+q)/36 := by linarith
  have hx := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x+y))
  have hy := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (x-y))
  have h : (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by ring
  nlinarith only [hx,hy,congrArg (fun z : ℝ ↦ ((1-qMax)/36)*z) h]

def ginibreAngularIncrementWeight (q : ℝ) : ℝ :=
  (1-Real.sqrt ((1+q)/(3*(1-q))))/2

theorem ginibreAngularIncrementWeight_coefficients
    (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let b₀ := ginibreAngularIncrementWeight q
    let b₁ := 1-b₀
    ((1-q)/3)*(b₀^2+b₁^2) = (2-q)/9 ∧
    ((1-q)/3)*(2*b₀*b₁) = (1-2*q)/9 := by
  let s := Real.sqrt ((1+q)/(3*(1-q)))
  have hn : 0 < 1-q := sub_pos.mpr hBulk
  have hs : s^2 * (3*(1-q)) = 1+q := by
    unfold s
    rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
    exact div_mul_cancel₀ _ (by positivity)
  change ((1-q)/3)*(((1-s)/2)^2+(1-(1-s)/2)^2) = (2-q)/9 ∧
    ((1-q)/3)*(2*((1-s)/2)*(1-(1-s)/2)) = (1-2*q)/9
  constructor <;> nlinarith only [hs]

/-- The cyclic sum of the local quadratic form becomes the negative squared
norm of the transformed increments, as in Lemma 11.22. -/
theorem sum_ginibreAngularQuadratic_eq_incrementSq
    {J : Type*} [Fintype J] (prev : J ≃ J) (x : J → ℝ)
    (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let b₀ := ginibreAngularIncrementWeight q
    let b₁ := 1-b₀
    (∑ i, ginibreAngularQuadratic q (x (prev i)) (x i)) =
      -((1-q)/3) * ∑ i, (b₀*x (prev i)+b₁*x i)^2 := by
  let b₀ := ginibreAngularIncrementWeight q
  let b₁ := 1-b₀
  let w := (1-q)/3
  let c := -((2-q)/18)+w*b₀^2
  obtain ⟨hSq,hCross⟩ := ginibreAngularIncrementWeight_coefficients q hq hBulk
  change w*(b₀^2+b₁^2) = (2-q)/9 at hSq
  change w*(2*b₀*b₁) = (1-2*q)/9 at hCross
  have hPoint (a b : ℝ) :
      ginibreAngularQuadratic q a b + w*(b₀*a+b₁*b)^2 = c*(a^2-b^2) := by
    unfold ginibreAngularQuadratic c
    linear_combination b^2*hSq + (a*b)*hCross
  have hPrev : (∑ i, x (prev i)^2) = ∑ i, x i^2 := prev.sum_comp (fun i ↦ x i^2)
  have hSum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hPoint (x (prev i)) (x i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hPrev,sub_self,mul_zero] at hSum
  change _ = -w * _
  linarith only [hSum]

end NHBandPoisson
