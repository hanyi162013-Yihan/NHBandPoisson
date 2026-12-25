module

public import NHBandPoisson.CrossoverCompactCubicTensorMoment
public import NHBandPoisson.CrossoverCompactCubicTemporalSum
public import NHBandPoisson.CrossoverCompactQuarticPressure

/-! The paper's explicit compact pressure constants after evaluating
the cubic covariance sum, the quartic mean and the geometric terms. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def crossoverCompactCriticalCubicVariance (k : ℕ) : ℝ :=
  (Real.sqrt 3/2-5/6)*(((k:ℝ)^3+k)/2)

theorem crossoverCompactCriticalCubicVariance_nonneg (k : ℕ) :
    0≤crossoverCompactCriticalCubicVariance k := by
  have h₀ := Real.sqrt_nonneg (3:ℝ)
  have h₁ : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have h₂ : (5:ℝ)/3≤Real.sqrt 3 := by nlinarith
  unfold crossoverCompactCriticalCubicVariance
  exact mul_nonneg (by linarith only [h₂]) (by positivity)

theorem crossoverCompactCriticalCubicVariance_eq_crossingSum (k : ℕ) :
    let s := Real.sqrt 3
    let r := s-2
    let v := 3*s/2
    let H := crossoverCompactHermitianBasis k
    (∑ p,∑ j,∑ i,((H i*H j*H p).trace.re)^2)*
      ((v^3/(54:ℝ)^2)*(crossoverCompactCubicCrossing 1 r r 1+
        2*(∑' n : ℕ,crossoverCompactCubicCrossing (r^(n+1)) (r^(n+2)) (r^n) (r^(n+1)))))=
      crossoverCompactCriticalCubicVariance k := by
  intro s r v H
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hr : |r|<1 := by
    dsimp only [r]
    apply abs_lt.mpr
    constructor <;> nlinarith
  rw [show (∑ p,∑ j,∑ i,((H i*H j*H p).trace.re)^2)=_ from
    sum_sq_crossoverCompactHermitianBasis_cubicTrace k,
    crossoverCompactCubicCrossing_total r hr,
    show (v^3/(54:ℝ)^2)*(4*(1-r)*(1-r^2)^2/(1+r+r^2))=_ from
      crossoverCompactCubicCrossing_critical_scalar,crossoverCompactCriticalCubicVariance]
  exact mul_comm _ _

theorem crossoverCompactCriticalPressure_constants (k : ℕ) :
    let s := Real.sqrt 3
    let a := (1-s/3)/2
    let b := 1-a
    let v := 3*s/2
    let r := s-2
    let curvature := (k:ℝ)*((k:ℝ)^2-1)/2
    ((s/4-1/2)*(k:ℝ)^3-(k:ℝ)/16)-crossoverCompactCriticalCubicVariance k/2-
      ((a*b)^2/36)*(2*(k:ℝ)*((k:ℝ)^2-1)*v^2*(1-r^2))-
      (1-b^2)*v*curvature/6-curvature/4=(-14*(k:ℝ)^3+7*(k:ℝ))/48 := by
  intro s a b v r curvature
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hab : a*b=1/6 := by dsimp only [a,b]; nlinarith only [hs]
  have hr₂ : r^2=7-4*s := by dsimp only [r]; nlinarith only [hs]
  have hv₂ : v^2=27/4 := by dsimp only [v]; nlinarith only [hs]
  have hb₂ : b^2=1/3+s/6 := by dsimp only [a,b]; nlinarith only [hs]
  have hHaar : (1-b^2)*v=s-3/4 := by rw [hb₂]; dsimp only [v]; nlinarith only [hs]
  rw [hab,hr₂,hv₂,hHaar,crossoverCompactCriticalCubicVariance]
  change ((s/4-1/2)*(k:ℝ)^3-(k:ℝ)/16)-((s/2-5/6)*(((k:ℝ)^3+k)/2))/2-
      ((1/6)^2/36)*(2*(k:ℝ)*((k:ℝ)^2-1)*(27/4)*(1-(7-4*s)))-
      (s-3/4)*curvature/6-curvature/4=_
  dsimp only [curvature]
  ring

end NHBandPoisson
