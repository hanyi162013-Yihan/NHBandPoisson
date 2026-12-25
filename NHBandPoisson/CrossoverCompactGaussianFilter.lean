module

public import NHBandPoisson.CrossoverScalarARPrecision
public import NHBandPoisson.GinibreAngularLinearFilter

/-! The inverse compact filter on Gaussian heat increments has the
same scalar periodized coefficients as the additive Hessian. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem crossoverScalarARScale_eq_compact (q : ℝ) (hq : 0≤q) (hBulk : q<1) :
    crossoverScalarARScale q = (2*(1-q)/3)*(1-ginibreAngularIncrementWeight q)^2 := by
  let c := 3*(1-q)
  let s := Real.sqrt ((1+q)/c)
  let d := Real.sqrt ((2-q)^2-(1-2*q)^2)
  have hc : 0<c := by dsimp only [c]; linarith
  have hq' : 0≤1+q := by linarith
  have hS : s^2*c=1+q := by
    unfold s
    rw [Real.sq_sqrt (div_nonneg hq' hc.le),div_mul_cancel₀ _ hc.ne']
  have hRadicand : (2-q)^2-(1-2*q)^2=(1+q)*c := by dsimp only [c]; ring
  have hD : d=s*c := by
    apply (Real.sqrt_eq_iff_eq_sq (by rw [hRadicand]; exact mul_nonneg hq' hc.le)
      (mul_nonneg (Real.sqrt_nonneg _) hc.le)).mpr
    change (2-q)^2-(1-2*q)^2=(s*c)^2
    rw [hRadicand,← hS]
    ring
  change (2-q+d)/9 = (2*(1-q)/3)*(1-(1-s)/2)^2
  rw [hD]
  calc
    _ = ((1-q)+(1+q)/3+2*(1-q)*s)/6 := by dsimp only [c]; ring
    _ = (2*(1-q)/3)*(1-(1-s)/2)^2 := by
      have h : (1-q)*s^2=(1+q)/3 := by dsimp only [c] at hS; linarith only [hS]
      linear_combination - (1/6:ℝ) * h

theorem crossoverScalarARParameter_eq_compact (q : ℝ) (hq : 0≤q) (hBulk : q<1) :
    crossoverScalarARParameter q =
      -ginibreAngularIncrementWeight q/(1-ginibreAngularIncrementWeight q) := by
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  have hb : 0<b := by unfold b a ginibreAngularIncrementWeight; linarith [Real.sqrt_nonneg ((1+q)/(3*(1-q)))]
  have hc : 0<2*(1-q)/3 := by linarith
  have hCoeff := (ginibreAngularIncrementWeight_coefficients q hq hBulk).2
  change ((1-q)/3)*(2*a*b)=(1-2*q)/9 at hCoeff
  change -(1-2*q)/(9*crossoverScalarARScale q)=-a/b
  rw [crossoverScalarARScale_eq_compact q hq hBulk]
  change -(1-2*q)/(9*((2*(1-q)/3)*b^2))=-a/b
  apply (div_eq_div_iff (by positivity) hb.ne').mpr
  have h : (1-2*q)=9*((2*(1-q)/3)*a*b) := by linarith only [hCoeff]
  rw [h]
  ring

theorem crossoverScalarARWeight_eq_compact (q : ℝ) (hq : 0≤q) (hBulk : q<1) (L j : ℕ) :
    let a := ginibreAngularIncrementWeight q
    let b := 1-a
    let r := -a/b
    crossoverScalarARWeight q L j =
      (Real.sqrt (2*(1-q)/3))⁻¹*(b*(1-r^L))⁻¹*r^j := by
  intro a b r
  have hb : 0<b := by unfold b a ginibreAngularIncrementWeight; linarith [Real.sqrt_nonneg ((1+q)/(3*(1-q)))]
  have hc : 0≤2*(1-q)/3 := by linarith
  rw [crossoverScalarARWeight,crossoverScalarARParameter_eq_compact q hq hBulk]
  rw [crossoverScalarARScale_eq_compact q hq hBulk]
  change (Real.sqrt ((2*(1-q)/3)*b^2))⁻¹*(1-r^L)⁻¹*r^j =
    (Real.sqrt (2*(1-q)/3))⁻¹*(b*(1-r^L))⁻¹*r^j
  rw [Real.sqrt_mul hc,Real.sqrt_sq hb.le,mul_inv_rev,mul_inv_rev]
  ring

end NHBandPoisson
