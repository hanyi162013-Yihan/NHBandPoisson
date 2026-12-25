module

public import NHBandPoisson.GinibreAngularQuadratic
public import NHBandPoisson.GinibreAngularTaylorCoefficients
public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! The quadratic part of the angular logarithm in the new matrix increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem sum_ginibreAngularLogQuadratic_eq_incrementTrace {J : Type*} [Fintype J]
    (prev : J ≃ J) (ξ : J → M) (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    (∑ j, ginibreAngularLogQuadratic q (ξ (prev j)) (ξ j)) =
      -((1-(q:ℂ))/3) * ∑ j, (((β₀:ℂ) • ξ (prev j) + (β₁:ℂ) • ξ j)^2).trace := by
  let b := ginibreAngularIncrementWeight q
  let c := 1-b
  let β₀ : ℂ := b
  let β₁ : ℂ := c
  let w : ℂ := (1-(q:ℂ))/3
  let d : ℂ := -((2-(q:ℂ))/18)+w*β₀^2
  obtain ⟨hSq,hProd⟩ := ginibreAngularIncrementWeight_coefficients q hq hBulk
  have hSq' : w*(β₀^2+β₁^2) = (2-(q:ℂ))/9 := by
    dsimp only [w,β₀,β₁,c,b]
    exact_mod_cast hSq
  have hProd' : w*(2*β₀*β₁) = (1-2*(q:ℂ))/9 := by
    dsimp only [w,β₀,β₁,c,b]
    exact_mod_cast hProd
  have hPoint (X Y : M) :
      ginibreAngularLogQuadratic q X Y + w*((β₀ • X+β₁ • Y)^2).trace =
        d*((X^2).trace-(Y^2).trace) := by
    have hExp : ((β₀ • X+β₁ • Y)^2).trace =
        β₀^2*(X^2).trace+β₁^2*(Y^2).trace+(2*β₀*β₁)*(X*Y).trace := by
      simp only [pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
        Matrix.trace_mul_comm Y X]
      ring
    rw [ginibreAngularLogQuadratic_eq,hExp]
    unfold d
    linear_combination (Y^2).trace*hSq' + (X*Y).trace*hProd'
  have hPrev : (∑ j, ((ξ (prev j))^2).trace) = ∑ j, ((ξ j)^2).trace :=
    prev.sum_comp (fun j ↦ ((ξ j)^2).trace)
  have hSum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ hPoint (ξ (prev j)) (ξ j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hPrev,sub_self,mul_zero] at hSum
  change _ = -w * _
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hSum

theorem sum_re_ginibreAngularLogQuadratic_eq_incrementSq {J : Type*} [Fintype J]
    (prev : J ≃ J) (ξ : J → M) (hξ : ∀ j, (ξ j).IsHermitian) (q : ℝ) (hq : 0 ≤ q) (hBulk : q < 1) :
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    (∑ j, (ginibreAngularLogQuadratic q (ξ (prev j)) (ξ j)).re) =
      -((1-q)/3) * ∑ j, ginibreHilbertSchmidtSq (β₀ • ξ (prev j) + β₁ • ξ j) := by
  dsimp only
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  have h := congrArg Complex.re (sum_ginibreAngularLogQuadratic_eq_incrementTrace prev ξ q hq hBulk)
  have hC : -((1-(q:ℂ))/3) = ((-((1-q)/3):ℝ):ℂ) := by push_cast; ring
  rw [hC,Complex.re_ofReal_mul] at h
  simp only [Complex.re_sum] at h
  have hTrace (j : J) :
      (((β₀ : ℂ) • ξ (prev j)+(β₁ : ℂ) • ξ j)^2).trace.re =
        ginibreHilbertSchmidtSq (β₀ • ξ (prev j)+β₁ • ξ j) := by
    have hU : (β₀ • ξ (prev j)+β₁ • ξ j : M).IsHermitian :=
      ((hξ _).smul (IsSelfAdjoint.all β₀)).add ((hξ _).smul (IsSelfAdjoint.all β₁))
    change (((β₀ • ξ (prev j)+β₁ • ξ j : M))^2).trace.re = _
    rw [ginibreHilbertSchmidtSq,hU.eq,pow_two]
  have hSum : (∑ j, (((β₀ : ℂ) • ξ (prev j)+(β₁ : ℂ) • ξ j)^2).trace.re) =
      ∑ j, ginibreHilbertSchmidtSq (β₀ • ξ (prev j)+β₁ • ξ j) :=
    Finset.sum_congr rfl fun j _ ↦ hTrace j
  rw [← hSum]
  simpa only [Complex.re_sum] using h

end NHBandPoisson
