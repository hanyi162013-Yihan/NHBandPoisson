module

public import NHBandPoisson.CrossoverScalarLagCovariance

/-! The periodized scalar AR filter has the paper's variance and
lag correlation at the critical compact saddle. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem crossoverScalarARParameter_critical :
    crossoverScalarARParameter 0=Real.sqrt 3-2 := by
  let s := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0≤s := Real.sqrt_nonneg _
  have hb : crossoverScalarARScale 0=(2+s)/9 := by
    norm_num [crossoverScalarARScale,s]
  unfold crossoverScalarARParameter
  rw [hb]
  change -(1-(2:ℝ)*0)/(9*((2+s)/9))=s-2
  apply (div_eq_iff (by positivity : (9:ℝ)*((2+s)/9)≠0)).mpr
  nlinarith only [hs]

theorem crossoverScalarInfiniteVariance_critical :
    crossoverScalarInfiniteVariance 0=3*Real.sqrt 3/2 := by
  let s := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0<s := Real.sqrt_pos.mpr (by norm_num)
  have hb : crossoverScalarARScale 0=(2+s)/9 := by norm_num [crossoverScalarARScale,s]
  have hd : (2+s)/9*(1-(s-2)^2)=2*s/9 := by
    have h₂ : (s-2)^2=7-4*s := by nlinarith only [hs]
    rw [h₂]
    nlinarith only [hs]
  rw [crossoverScalarInfiniteVariance,crossoverScalarARParameter_critical,hb]
  change (((2+s)/9)*(1-(s-2)^2))⁻¹=3*s/2
  rw [hd,inv_eq_one_div]
  apply (div_eq_iff (by positivity : 2*s/9≠0)).mpr
  nlinarith only [hs]

end NHBandPoisson
