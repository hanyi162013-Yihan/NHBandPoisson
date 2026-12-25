module

public import NHBandPoisson.GinibreAngularQuadratic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The cyclic linear part of the angular change has an explicit geometric inverse. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

def ginibreCyclicGeometricSum (prev : J → J) (a : ℝ) (N : ℕ) (y : J → E) (i : J) : E :=
  ∑ j ∈ Finset.range N, a^j • y (prev^[j] i)

theorem ginibreCyclicGeometricSum_sub_step (prev : J → J) (a : ℝ) (N : ℕ) (y : J → E) (i : J) :
    ginibreCyclicGeometricSum prev a N y i - a • ginibreCyclicGeometricSum prev a N y (prev i) =
      y i-a^N • y (prev^[N] i) := by
  induction N with
  | zero => simp [ginibreCyclicGeometricSum]
  | succ N ih =>
    have hLast : a • (a^N • y (prev^[N] (prev i))) = a^(N+1) • y (prev^[N+1] i) := by
      rw [Function.iterate_succ_apply,pow_succ,smul_smul,mul_comm a]
    have hStep (i : J) : ginibreCyclicGeometricSum prev a (N+1) y i =
        ginibreCyclicGeometricSum prev a N y i+a^N • y (prev^[N] i) := by
      unfold ginibreCyclicGeometricSum
      rw [Finset.sum_range_succ]
    rw [hStep i,hStep (prev i),smul_add,hLast]
    calc
      _ = (ginibreCyclicGeometricSum prev a N y i -
          a • ginibreCyclicGeometricSum prev a N y (prev i)) +
          a^N • y (prev^[N] i)-a^(N+1) • y (prev^[N+1] i) := by abel
      _ = _ := by rw [ih]; abel

def ginibreCyclicLinearFilter (prev : J → J) (β₀ β₁ : ℝ) (y : J → E) (i : J) : E :=
  β₀ • y (prev i)+β₁ • y i

def ginibreCyclicLinearFilterInverse (prev : J → J) (β₀ β₁ : ℝ) (N : ℕ) (y : J → E) (i : J) : E :=
  let a := -β₀/β₁
  (β₁*(1-a^N))⁻¹ • ginibreCyclicGeometricSum prev a N y i

private theorem ginibreCyclicLinearFilter_eq_smul_sub (prev : J → J) (β₀ β₁ : ℝ)
    (hβ : β₁ ≠ 0) (y : J → E) (i : J) :
    ginibreCyclicLinearFilter prev β₀ β₁ y i = β₁ • (y i-(-β₀/β₁) • y (prev i)) := by
  unfold ginibreCyclicLinearFilter
  rw [smul_sub,smul_smul,show β₁*(-β₀/β₁) = -β₀ by field_simp,neg_smul,sub_neg_eq_add,add_comm]

private theorem ginibreCyclicGeometricSum_filterComm (prev : J → J) (β₀ β₁ a : ℝ) (N : ℕ)
    (y : J → E) (i : J) :
    ginibreCyclicGeometricSum prev a N (ginibreCyclicLinearFilter prev β₀ β₁ y) i =
      ginibreCyclicLinearFilter prev β₀ β₁ (ginibreCyclicGeometricSum prev a N y) i := by
  unfold ginibreCyclicGeometricSum ginibreCyclicLinearFilter
  simp only [smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Function.iterate_succ_apply' (f := prev) j,Function.iterate_succ_apply]

theorem ginibreCyclicLinearFilter_leftRightInverse (prev : J → J) (β₀ β₁ : ℝ)
    (N : ℕ) (hN : 0 < N) (hCycle : ∀ i, prev^[N] i=i)
    (hβ : β₁ ≠ 0) (hContract : |(-β₀/β₁)| < 1) :
    Function.LeftInverse (ginibreCyclicLinearFilterInverse (E:=E) prev β₀ β₁ N)
        (ginibreCyclicLinearFilter prev β₀ β₁) ∧
    Function.RightInverse (ginibreCyclicLinearFilterInverse (E:=E) prev β₀ β₁ N)
        (ginibreCyclicLinearFilter prev β₀ β₁) := by
  let a := -β₀/β₁
  let d := β₁*(1-a^N)
  have hPow : a^N < 1 := by
    exact (le_abs_self _).trans_lt (by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) hContract hN.ne')
  have hd : d ≠ 0 := mul_ne_zero hβ (sub_pos.mpr hPow).ne'
  have h (y : J → E) (i : J) :
      ginibreCyclicLinearFilter prev β₀ β₁ (ginibreCyclicGeometricSum prev a N y) i = d • y i := by
    rw [ginibreCyclicLinearFilter_eq_smul_sub prev β₀ β₁ hβ]
    change β₁ • (ginibreCyclicGeometricSum prev a N y i -
      a • ginibreCyclicGeometricSum prev a N y (prev i)) = _
    rw [ginibreCyclicGeometricSum_sub_step,hCycle i]
    calc
      _ = β₁ • ((1-a^N) • y i) := by rw [sub_smul,one_smul]
      _ = _ := smul_smul _ _ _
  have hCancel (y : E) : d⁻¹ • (d • y)=y := by
    rw [smul_smul,inv_mul_cancel₀ hd,one_smul]
  constructor
  · intro y
    funext i
    change d⁻¹ • ginibreCyclicGeometricSum prev a N (ginibreCyclicLinearFilter prev β₀ β₁ y) i = y i
    rw [ginibreCyclicGeometricSum_filterComm,h,hCancel]
  · intro y
    funext i
    change β₀ • (d⁻¹ • ginibreCyclicGeometricSum prev a N y (prev i)) +
      β₁ • (d⁻¹ • ginibreCyclicGeometricSum prev a N y i) = y i
    rw [smul_comm β₀ d⁻¹,smul_comm β₁ d⁻¹,← smul_add]
    change d⁻¹ • ginibreCyclicLinearFilter prev β₀ β₁ (ginibreCyclicGeometricSum prev a N y) i = _
    rw [h,hCancel]

theorem ginibreAngularIncrementWeight_contracts (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    1/2 ≤ β₁ ∧ |(-β₀/β₁)| < 1 := by
  let s := Real.sqrt ((1+q)/(3*(1-q)))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  have h₀ : β₀=(1-s)/2 := rfl
  have h₁ : β₁=(1+s)/2 := by unfold β₁; rw [h₀]; ring
  change 1/2 ≤ β₁ ∧ |(-β₀/β₁)| < 1
  rw [h₁,h₀]
  constructor
  · linarith
  · rw [abs_div,abs_neg,abs_of_pos (show 0 < (1+s)/2 by positivity)]
    apply (div_lt_one (by positivity)).mpr
    apply abs_lt.mpr
    constructor <;> linarith

section Norm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inverse's influence at lag `j` is bounded by the `j`th power of the contraction ratio. -/
theorem norm_ginibreCyclicLinearFilterInverse_le
    (prev : J → J) (β₀ β₁ : ℝ) (N : ℕ) (y : J → F) (i : J) :
    let a := -β₀/β₁
    ‖ginibreCyclicLinearFilterInverse prev β₀ β₁ N y i‖ ≤
      |(β₁*(1-a^N))⁻¹| * ∑ j ∈ Finset.range N, |a|^j*‖y (prev^[j] i)‖ := by
  intro a
  unfold ginibreCyclicLinearFilterInverse ginibreCyclicGeometricSum
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_pow,a]

end Norm

end NHBandPoisson
