module

public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import NHBandPoisson.SquareMomentComparison
public import NHBandPoisson.LocalizedProbabilityTotalVariation
public import Mathlib.MeasureTheory.Measure.Tilted

/-! A second exponential moment controls total variation of the
normalized tilt. Agreement on a high-mass set transfers the estimate
to another tilt. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem tilt_sub_const_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (a : ℝ) : μ.tilted (fun x ↦ f x-a) = μ.tilted f := by
  unfold Measure.tilted
  have he (x : X) : Real.exp (f x-a) = Real.exp (-a)*Real.exp (f x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he,integral_const_mul,mul_div_mul_left _ _ (Real.exp_ne_zero _)]

set_option maxHeartbeats 5900000 in
theorem tvDist_tilted_le_sqrt_centered_exp_secondMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) {a : ℝ}
    (hSecond : (∫ x, Real.exp (2*(f x-∫ y, f y ∂μ)) ∂μ) ≤ Real.exp a) :
    tvDist (μ.tilted f) μ ≤ Real.sqrt (Real.exp a-1) := by
  let m := ∫ y, f y ∂μ
  let F (x : X) := f x-m
  let E (x : X) := Real.exp (F x)
  let Z := ∫ x, E x ∂μ
  let d (x : X) := E x/Z
  have hF : Measurable F := hf.sub_const m
  have hFBound (x : X) : |F x| ≤ M+|m| :=
    (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have hFi : Integrable F μ := integrable_of_measurable_abs_le hF hFBound
  have hE : Integrable E μ := integrable_exp_of_measurable_abs_le hF hFBound
  have hMean : (∫ x, F x ∂μ) = 0 := by
    unfold F
    rw [integral_sub (integrable_of_measurable_abs_le hf hM) (integrable_const _),integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,m,sub_self]
  have hZ : 1 ≤ Z := by
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hFi hE
    rwa [hMean,Real.exp_zero] at h
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hd (x : X) : 0 ≤ d x := div_nonneg (Real.exp_pos _).le hZp.le
  have hdi : Integrable d μ := hE.div_const _
  have hSqE : Integrable (fun x ↦ (E x)^2) μ := by
    simp only [E,← Real.exp_nat_mul,Nat.cast_ofNat]
    have hBound (x : X) : |(2:ℝ)*F x| ≤ 2*(M+|m|) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hFBound x) (by norm_num)
    exact integrable_exp_of_measurable_abs_le (hF.const_mul (2:ℝ)) hBound
  have hSq : Integrable (fun x ↦ (d x)^2) μ := by
    simp only [d,div_pow]
    exact hSqE.div_const _
  have hLp : MemLp d 2 μ := (memLp_two_iff_integrable_sq hdi.aestronglyMeasurable).mpr hSq
  let A (x : X) := 1-d x
  have hA : MemLp A 2 μ := (memLp_const (1:ℝ)).sub hLp
  have hOne : (∫ x, d x ∂μ) = 1 := by
    unfold d
    rw [integral_div,div_self hZp.ne']
  have hASq : (∫ x, (A x)^2 ∂μ) ≤ Real.exp a-1 := by
    have he (x : X) : (A x)^2 = 1-2*d x+(d x)^2 := by unfold A; ring
    have hSub : Integrable (fun x ↦ 1-2*d x) μ :=
      (integrable_const (1:ℝ)).sub (hdi.const_mul (2:ℝ))
    simp_rw [he]
    rw [integral_add hSub hSq,
      integral_sub (integrable_const _) (hdi.const_mul _),integral_const_mul,hOne,integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    have hV : (∫ x, (d x)^2 ∂μ) ≤ Real.exp a := by
      have hZ2 : 1 ≤ Z^2 := one_le_pow₀ hZ
      have hE2 : (∫ x, (E x)^2 ∂μ) ≤ Real.exp a := by
        simp only [E,← Real.exp_nat_mul,Nat.cast_ofNat]
        exact hSecond
      simp only [d,div_pow,integral_div]
      exact (div_le_self (integral_nonneg fun _ ↦ sq_nonneg _) hZ2).trans hE2
    linarith only [hV]
  have hTilt : μ.tilted f = μ.withDensity (fun x ↦ ENNReal.ofReal (d x)) := by
    rw [← tilt_sub_const_eq μ f m]
    rfl
  have hdE : Integrable (fun x ↦ ENNReal.ofReal (d x)) μ := by
    refine ⟨hdi.aemeasurable.ennreal_ofReal.aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖ENNReal.ofReal (d x)‖ₑ ∂μ) < ∞
    simpa only [enorm_eq_self] using hdi.lintegral_lt_top
  rw [hTilt,tvDist_withDensity_self_eq_integral hdE]
  simp only [ENNReal.toReal_ofReal (hd _)]
  exact (integral_abs_le_sqrt_integral_sq hA).trans (Real.sqrt_le_sqrt hASq)

theorem tvDist_tilts_le_of_eq_on {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {f g : X → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) Q) (hg : Integrable (fun x ↦ Real.exp (g x)) Q)
    {A : Set X} (hA : MeasurableSet A) (he : EqOn f g A) :
    tvDist (Q.tilted f) (Q.tilted g) ≤ 2*((Q.tilted f).real Aᶜ+(Q.tilted g).real Aᶜ) := by
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  let _ : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hf
  let _ : IsProbabilityMeasure (Q.tilted g) := isProbabilityMeasure_tilted hg
  have hLe {u v : X → ℝ} (hU : Integrable (fun x ↦ Real.exp (u x)) Q)
      (hV : Integrable (fun x ↦ Real.exp (v x)) Q) (hUV : EqOn u v A)
      (hZ : (∫ x, Real.exp (v x) ∂Q) ≤ ∫ x, Real.exp (u x) ∂Q) :
      (Q.tilted u).restrict A ≤ (Q.tilted v).restrict A := by
    rw [Measure.tilted,Measure.tilted,restrict_withDensity hA,restrict_withDensity hA]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with x hx
    apply ENNReal.ofReal_le_ofReal
    rw [hUV hx]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (integral_exp_pos hV) hZ
  rcases le_total (∫ x, Real.exp (g x) ∂Q) (∫ x, Real.exp (f x) ∂Q) with h | h
  · have h := tvDist_le_of_restrict_le_smul (Q.tilted f) (Q.tilted g) hA le_rfl
      (by simpa only [ENNReal.ofReal_one,one_smul] using hLe hf hg he h)
    simpa only [sub_self,mul_zero,zero_add] using h
  · have h := tvDist_le_of_restrict_le_smul (Q.tilted g) (Q.tilted f) hA le_rfl
      (by simpa only [ENNReal.ofReal_one,one_smul] using hLe hg hf he.symm h)
    simpa only [sub_self,mul_zero,zero_add,tvDist_comm,add_comm] using h

end NHBandPoisson
