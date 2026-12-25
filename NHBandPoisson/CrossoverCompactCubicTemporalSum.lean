module

public import NHBandPoisson.CrossoverCompactCubicNormalization
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The scalar factors for the cubic crossing contractions at
a common edge and at a lagged edge. -/

@[expose] public noncomputable section

namespace NHBandPoisson

/-- The crossing contraction for two copies of the signed words
`AAB - ABB`, with the four normalized time covariances as arguments. -/
def crossoverCompactCubicCrossing (u v w z : ℝ) : ℝ :=
  (2*u^2*z+4*u*v*w)-(2*v^2*w+4*u*v*z)-
    (2*w^2*v+4*u*w*z)+(2*z^2*u+4*z*v*w)

theorem crossoverCompactCubicCrossing_same (r : ℝ) :
    crossoverCompactCubicCrossing 1 r r 1=4*(1-r)*(1-r+r^2) := by
  unfold crossoverCompactCubicCrossing
  ring

theorem crossoverCompactCubicCrossing_lag (r : ℝ) (n : ℕ) :
    crossoverCompactCubicCrossing (r^(n+1)) (r^(n+2)) (r^n) (r^(n+1))=
      (-6*r^2*(1-r)^2)*(r^3)^n := by
  rw [← pow_mul, Nat.mul_comm 3, pow_mul]
  simp only [crossoverCompactCubicCrossing,pow_add,pow_one]
  ring

theorem crossoverCompactCubicCrossing_total (r : ℝ) (hr : |r|<1) :
    crossoverCompactCubicCrossing 1 r r 1+
      2*(∑' n : ℕ,crossoverCompactCubicCrossing (r^(n+1)) (r^(n+2)) (r^n) (r^(n+1)))=
      4*(1-r)*(1-r^2)^2/(1+r+r^2) := by
  have hr₃ : |r^3|<1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr (by decide)
  have hq : 0<1+r+r^2 := by nlinarith [sq_nonneg (r+1/2)]
  have hr₃ne : 1-r^3≠0 := by have h := (abs_lt.mp hr₃).2; linarith
  simp_rw [crossoverCompactCubicCrossing_lag,crossoverCompactCubicCrossing_same]
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one hr₃]
  field_simp [hr₃ne,hq.ne']
  ring

theorem crossoverCompactCubicCrossing_critical_scalar :
    let s := Real.sqrt 3
    let r := s-2
    let v := 3*s/2
    (v^3/(54:ℝ)^2)*(4*(1-r)*(1-r^2)^2/(1+r+r^2))=s/2-5/6 := by
  intro s r v
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hq : 0<1+r+r^2 := by nlinarith [sq_nonneg (r+1/2)]
  have hr₂ : r^2=7-4*s := by dsimp only [r]; nlinarith only [hs]
  have hv₃ : v^3=81*s/8 := by
    have hs₃ : s^3=3*s := by rw [show (3:ℕ)=2+1 by decide,pow_succ,hs]
    dsimp only [v]
    rw [div_pow,mul_pow,hs₃]
    ring
  have hDen : 1+r+r^2=6-3*s := by rw [hr₂]; dsimp only [r]; ring
  rw [hv₃,hDen,hr₂]
  have hne : 6-3*s≠0 := hDen ▸ hq.ne'
  rw [← mul_div_assoc]
  apply (div_eq_iff hne).mpr
  dsimp only [r]
  linear_combination ((-648*s^2+3888*s-4860)/2916)*hs

end NHBandPoisson
