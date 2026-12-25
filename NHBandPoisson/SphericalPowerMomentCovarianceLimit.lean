module

public import NHBandPoisson.SphericalPowerMomentExactCovariance
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! Expanding the rising-factorial correction to first order recovers
the exact asymptotic covariance of all spherical power fluctuations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def sphericalPowerFactorAt (k : ℕ) (t : ℝ) : ℝ :=
  (∏ j ∈ Finset.range k, (1 + (j : ℝ) * t))⁻¹

theorem sphericalPowerFactorAt_zero (k : ℕ) : sphericalPowerFactorAt k 0 = 1 := by
  simp [sphericalPowerFactorAt]

theorem sphericalPowerMomentFactor_eq_factorAt (n k : ℕ) :
    sphericalPowerMomentFactor n k = sphericalPowerFactorAt k (((n + 1 : ℕ) : ℝ)⁻¹) := by
  let W := ((n + 1 : ℕ) : ℝ)
  have hW : W ≠ 0 := by dsimp [W]; positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hP : (∏ j ∈ Finset.range k, (1 + (j : ℝ) * W⁻¹)) =
      (∏ j ∈ Finset.range k, (W + (j : ℝ))) / W ^ k := by
    have hDen : (∏ _j ∈ Finset.range k, W) = W ^ k := by simp
    rw [← hDen, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    field_simp
  have hF : (n.factorial : ℝ) * ∏ j ∈ Finset.range k, (W + (j : ℝ)) =
      ((n + k).factorial : ℝ) := by
    have h := Nat.factorial_mul_ascFactorial n k
    rw [Nat.ascFactorial_eq_prod_range] at h
    dsimp [W]
    exact_mod_cast h
  change W ^ k * ((n.factorial : ℝ) / ((n + k).factorial : ℝ)) =
    (∏ j ∈ Finset.range k, (1 + (j : ℝ) * W⁻¹))⁻¹
  rw [hP, ← hF, inv_div]
  have hProd : (∏ j ∈ Finset.range k, (W + (j : ℝ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ ↦ by dsimp [W]; positivity)
  field_simp

theorem hasDerivAt_sphericalPowerFactorAt_zero (k : ℕ) :
    HasDerivAt (sphericalPowerFactorAt k) (-(∑ j ∈ Finset.range k, (j : ℝ))) 0 := by
  let f (j : ℕ) (t : ℝ) := 1 + (j : ℝ) * t
  have hf j : HasDerivAt (f j) (j : ℝ) 0 := by
    simpa only [f, mul_one, id_eq] using (((hasDerivAt_id (0 : ℝ)).const_mul (j : ℝ)).const_add 1)
  have h := HasDerivAt.fun_finsetProd (u := Finset.range k) (fun j _ ↦ hf j)
  have hAt : (∏ j ∈ Finset.range k, f j 0) = 1 := by simp [f]
  have hI := h.fun_inv (by rw [hAt]; exact one_ne_zero)
  change HasDerivAt (fun t : ℝ ↦ (∏ j ∈ Finset.range k, f j t)⁻¹) _ 0
  simpa only [f, mul_zero, add_zero, Finset.prod_const_one,
    one_smul, one_pow, div_one] using hI

theorem tendsto_sphericalPowerMomentFactor (k : ℕ) :
    Tendsto (fun n ↦ sphericalPowerMomentFactor n k) atTop (𝓝 1) := by
  have hW : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  have h := (hasDerivAt_sphericalPowerFactorAt_zero k).continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp hW)
  simpa only [Function.comp_def, sphericalPowerFactorAt_zero, sphericalPowerMomentFactor_eq_factorAt] using h

theorem sum_natCast_range_add (k l : ℕ) :
    (∑ j ∈ Finset.range (k + l), (j : ℝ)) =
      (∑ j ∈ Finset.range k, (j : ℝ)) + (∑ j ∈ Finset.range l, (j : ℝ)) + (k : ℝ) * (l : ℝ) := by
  rw [Finset.sum_range_add]
  simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem tendsto_sphericalPowerMomentFactor_interaction (k l : ℕ) :
    Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) *
      (sphericalPowerMomentFactor n (k + l) -
        sphericalPowerMomentFactor n k * sphericalPowerMomentFactor n l)) atTop (𝓝 (-(k : ℝ) * (l : ℝ))) := by
  let f (t : ℝ) := sphericalPowerFactorAt (k + l) t - sphericalPowerFactorAt k t * sphericalPowerFactorAt l t
  have hD : HasDerivAt f (-(k : ℝ) * (l : ℝ)) 0 := by
    have h := (hasDerivAt_sphericalPowerFactorAt_zero (k + l)).sub
      ((hasDerivAt_sphericalPowerFactorAt_zero k).mul (hasDerivAt_sphericalPowerFactorAt_zero l))
    simp only [sphericalPowerFactorAt_zero, one_mul, mul_one, sum_natCast_range_add] at h
    convert h using 1
    ring
  have hf : f 0 = 0 := by simp [f, sphericalPowerFactorAt_zero]
  have hW : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by exact_mod_cast Nat.le_succ n) tendsto_natCast_atTop_atTop
  have h := hD.tendsto_slope.comp (tendsto_inv_atTop_nhdsGT_zero.comp hW |>.mono_right (nhdsGT_le_nhdsNE 0))
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, slope_def_field, hf, sub_zero, div_inv_eq_mul,
    f, ← sphericalPowerMomentFactor_eq_factorAt]
  ring

theorem tendsto_width_mul_covariance_sphericalPowerMoment (k l : ℕ) :
    Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) *
      cov[sphericalPowerMoment k, sphericalPowerMoment l; sphericalCoordinateShareLaw (n + 1)])
      atTop (𝓝 (((k + l).factorial : ℝ) -
        (1 + (k : ℝ) * (l : ℝ)) * (k.factorial : ℝ) * (l.factorial : ℝ))) := by
  let A := (k.factorial : ℝ) * (l.factorial : ℝ)
  let B := ((k + l).factorial : ℝ)
  have h := ((tendsto_sphericalPowerMomentFactor (k + l)).mul_const (B - A)).add
    ((tendsto_sphericalPowerMomentFactor_interaction k l).const_mul A)
  have hTarget : 1 * (B - A) + A * (-(k : ℝ) * (l : ℝ)) =
      B - (1 + (k : ℝ) * (l : ℝ)) * (k.factorial : ℝ) * (l.factorial : ℝ) := by dsimp [A]; ring
  rw [hTarget] at h
  refine h.congr fun n ↦ ?_
  rw [covariance_sphericalPowerMoment, sphericalPowerMomentMean, sphericalPowerMomentMean]
  dsimp [A, B]
  have hWn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end NHBandPoisson
