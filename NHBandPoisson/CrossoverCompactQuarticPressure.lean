module

public import NHBandPoisson.CrossoverCompactGaussianQuarticMoment
public import NHBandPoisson.CrossoverCompactLinearGeometryConstants

/-! The explicit Gaussian mean evaluates the ordinary compact
quartic pressure at the critical filter used in the crossover. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem crossoverCompactGaussianQuarticMean_scale (k : ℕ) (q c r a d : ℝ) :
    crossoverCompactGaussianQuarticMean k q (c*r) (c*a) (c*d)=
      c^4*crossoverCompactGaussianQuarticMean k q r a d := by
  simp only [crossoverCompactGaussianQuarticMean]
  ring

theorem crossoverCompactCriticalAngularFilter_parameters :
    let a := ginibreAngularIncrementWeight 0
    let b := 1-a
    let d := -a/b
    let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
    let s := Real.sqrt 3
    a=(1-s/3)/2 ∧ b=(1+s/3)/2 ∧ d=s-2 ∧ r^2=s ∧ (b⁻¹)^2=s*(1-d^2) ∧
      0<b ∧ 0<1-d^2 := by
  intro a b d r s
  have hs₀ : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₁ : 1<s := by nlinarith
  have hs₂ : s<2 := by nlinarith
  have hsInv : Real.sqrt (1/3)=s/3 := by
    have h₀ : 0≤s/3 := by positivity
    have hSq : (Real.sqrt (1/3))^2=(s/3)^2 := by
      rw [Real.sq_sqrt (by norm_num),div_pow,hs]
      norm_num
    rwa [sq_eq_sq_iff_abs_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg h₀] at hSq
  have ha : a=(1-s/3)/2 := by
    unfold a ginibreAngularIncrementWeight
    rw [show (1+(0:ℝ))/(3*(1-0))=1/3 by norm_num,hsInv]
  have hb : b=(1+s/3)/2 := by dsimp only [b]; rw [ha]; ring
  have hb₀ : 0<b := by rw [hb]; positivity
  have hd : d=s-2 := by
    change -a/b=_
    apply (div_eq_iff hb₀.ne').mpr
    rw [ha,hb]
    nlinarith only [hs]
  have hd₀ : 0<1-d^2 := by rw [hd]; nlinarith
  have hdb : d*b= -a := by dsimp only [d]; field_simp [hb₀.ne']
  have hDen : b^2*(1-d^2)=s/3 := by
    calc
      _ = b^2-(d*b)^2 := by ring
      _ = _ := by rw [hdb,ha,hb]; ring
  have hi : (b⁻¹)^2=s*(1-d^2) := by
    rw [inv_pow,inv_eq_one_div]
    apply (div_eq_iff (pow_ne_zero _ hb₀.ne')).mpr
    rw [show s*(1-d^2)*b^2=s*(b^2*(1-d^2)) by ring,hDen]
    nlinarith only [hs]
  have hr : r^2=s := by
    change (Real.sqrt ((b⁻¹)^2/(1-d^2)))^2=s
    rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hd₀.le),hi,mul_div_cancel_right₀ _ hd₀.ne']
  exact ⟨ha,hb,hd,hr,hi,hb₀,hd₀⟩

theorem crossoverCompactGaussianQuarticMean_critical_filter (k : ℕ) :
    let a := ginibreAngularIncrementWeight 0
    let b := 1-a
    let d := -a/b
    let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
    (9/4)*crossoverCompactGaussianQuarticMean k 0 r b⁻¹ (d*r)=
      (Real.sqrt 3/4-1/2)*(k:ℝ)^3-(k:ℝ)/16 := by
  intro a b d r
  let s := Real.sqrt 3
  let c := Real.sqrt (3/2)
  have hc : c^2=3/2 := Real.sq_sqrt (by norm_num)
  have hParameters : a=(1-s/3)/2 ∧ b=(1+s/3)/2 ∧ d=s-2 ∧ r^2=s ∧
      (b⁻¹)^2=s*(1-d^2) ∧ 0<b ∧ 0<1-d^2 := crossoverCompactCriticalAngularFilter_parameters
  obtain ⟨_,_,hd,hr,hi,_,_⟩ := hParameters
  have hR : (c*r)^2=3*s/2 := by rw [mul_pow,hc,hr]; ring
  have hA : (c*b⁻¹)^2=(3*s/2)*(1-(s-2)^2) := by rw [mul_pow,hc,hi,hd]; ring
  have hD : c*(d*r)=(s-2)*(c*r) := by rw [hd]; ring
  have h4 : c^4=9/4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hc]; norm_num
  rw [← h4,← crossoverCompactGaussianQuarticMean_scale]
  exact crossoverCompactGaussianQuarticMean_zero_paper k _ _ _ hR hD hA

theorem crossoverCompactLinearActionRealLimit_eq_geometryConstants (k : ℕ) (T S q : ℝ) :
    let a := ginibreAngularIncrementWeight q
    let b := 1-a
    let d := -a/b
    let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
    let α := ginibreAngularIncrementWeight 0
    let β := 1-α
    crossoverCompactLinearActionRealLimit k T S q =
      (T*S)*crossoverCompactGaussianQuarticMean k q r b⁻¹ (d*r)-
        ((1-q)/36)*((a*b)^2*((T*S)*((r*b⁻¹)^2*(2*(k:ℝ)*((k:ℝ)^2-1)))))+
        ((k:ℝ)^3*T/3)*((β*b⁻¹)^2+(α*r+β*(d*r))^2) := by
  intro a b d r α β
  rw [crossoverCompactLinearActionRealLimit_eq_quartic_and_geometry]
  dsimp only
  rw [integral_crossoverCompactStandardizedQuartic_adjacent]

end NHBandPoisson
