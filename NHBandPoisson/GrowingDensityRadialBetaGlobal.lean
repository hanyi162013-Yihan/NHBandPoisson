module

public import NHBandPoisson.GrowingDensityBetaResponse
public import NHBandPoisson.GrowingDensityLocalTiltTaylor
public import Mathlib.MeasureTheory.Integral.Prod

/-! The conditional radial response stays bounded by the spectral radius
times the width even outside the good event. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

def growingDensityRadialBetaResponse (n : ℕ) (v t : ℝ) : ℝ :=
  1-(1+v/((n:ℝ)+2))/(growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t)

theorem measurable_growingDensityPinBetaMoment (n a : ℕ) :
    Measurable (growingDensityPinBetaMoment n a) := by
  let f (p : ℝ×ℝ) :=
    growingDensityPinBeta n p.2*p.2^a*Real.exp (((n:ℝ)+2)*p.1*p.2)
  have hf : Continuous f := by unfold f growingDensityPinBeta; fun_prop
  have h := (hf.measurable.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) 1))).measurable
  unfold growingDensityPinBetaMoment
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h

theorem measurable_growingDensityRadialBetaResponse (n : ℕ) :
    Measurable (fun p : ℝ×ℝ ↦ growingDensityRadialBetaResponse n p.1 p.2) := by
  have h₀ : Measurable (fun p : ℝ×ℝ ↦ growingDensityPinBetaMoment n 0 p.2) :=
    (measurable_growingDensityPinBetaMoment n 0).comp measurable_snd
  have h₁ : Measurable (fun p : ℝ×ℝ ↦ growingDensityPinBetaMoment n 1 p.2) :=
    (measurable_growingDensityPinBetaMoment n 1).comp measurable_snd
  unfold growingDensityRadialBetaResponse
  exact measurable_const.sub ((measurable_const.add (measurable_fst.div_const _)).div
    (h₀.add (measurable_fst.mul h₁)))

theorem growingDensityRadialBetaResponse_nonneg_and_le (n : ℕ) {v t : ℝ}
    (hv : -1≤v) (ht : 0≤t) :
    0≤growingDensityRadialBetaResponse n v t ∧
      growingDensityRadialBetaResponse n v t≤((n:ℝ)+2)*t := by
  let W := (n:ℝ)+2
  let f (u : ℝ) := growingDensityPinBeta n u*(1+v*u)*Real.exp (W*t*u)
  let g (u : ℝ) := f u*(1-Real.exp (-(W*t*u)))
  let D := ∫ u in (0:ℝ)..1,f u
  have hWt : 0≤W*t := by unfold W; positivity
  have hf : Continuous f := by unfold f growingDensityPinBeta; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hD : 0<D := by
    unfold D f W
    rw [growingDensityPinBeta_weight_normalizer]
    exact growingDensityPinBeta_weight_normalizer_pos n hv
  have hf₀ (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : 0≤f u := by
    have hvu : 0≤1+v*u := by nlinarith [mul_le_mul_of_nonneg_right hv hu.1,hu.2]
    unfold f growingDensityPinBeta
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr hu.2) _)) hvu) (Real.exp_nonneg _)
  have hEq : growingDensityRadialBetaResponse n v t = (∫ u in (0:ℝ)..1,g u)/D := by
    have hg' (u : ℝ) : g u=f u-f u*Real.exp (-(W*t*u)) := by unfold g; ring
    simp_rw [hg']
    have hExp : Continuous (fun u : ℝ ↦ Real.exp (-(W*t*u))) := by fun_prop
    have hExpProd : Continuous (fun u ↦ f u*Real.exp (-(W*t*u))) := hf.mul hExp
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hExpProd.intervalIntegrable _ _)]
    change growingDensityRadialBetaResponse n v t =
      (D-(∫ u in (0:ℝ)..1,f u*Real.exp (-(W*t*u))))/D
    rw [sub_div,div_self hD.ne']
    unfold growingDensityRadialBetaResponse
    congr 1
    exact (growingDensityPinBeta_tilted_response n v t).symm
  have hg₀ (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : 0≤g u := by
    have he : Real.exp (-(W*t*u))≤1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hWt hu.1])
    exact mul_nonneg (hf₀ u hu) (sub_nonneg.mpr he)
  have hgBound (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : g u≤(W*t)*f u := by
    have he : 1-Real.exp (-(W*t*u))≤W*t*u := by
      linarith [Real.add_one_le_exp (-(W*t*u))]
    have hs := he.trans (mul_le_of_le_one_right hWt hu.2)
    exact (mul_le_mul_of_nonneg_left hs (hf₀ u hu)).trans_eq (mul_comm _ _)
  have hInt : (∫ u in (0:ℝ)..1,g u)≤(W*t)*D := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
      ((hf.const_mul _).intervalIntegrable _ _) hgBound
  rw [hEq]
  exact ⟨div_nonneg (intervalIntegral.integral_nonneg zero_le_one hg₀) hD.le,
    (div_le_iff₀ hD).mpr hInt⟩

theorem abs_growingDensityRadialBetaResponse_localTilt_le (n : ℕ) {v q : ℝ}
    (hv : -1≤v) (hq : 0≤q) (a b : ℝ) :
    |growingDensityRadialBetaResponse n v (growingDensityLocalTilt q a b 1)|≤
      3*((n:ℝ)+2)*q := by
  obtain ⟨ht,ht'⟩ := growingDensityLocalTilt_nonneg_and_le hq a b
  obtain ⟨h₀,h⟩ := growingDensityRadialBetaResponse_nonneg_and_le n hv ht
  rw [abs_of_nonneg h₀]
  exact (h.trans (mul_le_mul_of_nonneg_left ht' (by positivity))).trans_eq (by ring)

/-- Convert the beta quotient estimate for the conditional Laplace
transform into the estimate for the conditional disk response. -/
theorem abs_growingDensityRadialBetaResponse_sub_le_of_quotient
    (n : ℕ) (v t ε : ℝ)
    (h : |(1+v/((n:ℝ)+2))/(growingDensityPinBetaMoment n 0 t+
          v*growingDensityPinBetaMoment n 1 t)-
        (1-t+(t^2/(1-t)-t*v)/((n:ℝ)+2))|≤ε) :
    |growingDensityRadialBetaResponse n v t-
        (t+(t*v-t^2/(1-t))/((n:ℝ)+2))|≤ε := by
  convert h using 1
  unfold growingDensityRadialBetaResponse
  rw [← abs_neg]
  congr 1
  ring

end NHBandPoisson
