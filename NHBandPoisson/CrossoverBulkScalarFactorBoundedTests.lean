module

public import NHBandPoisson.CrossoverBulkScalarFactorTiltedMean

/-! Absolute mean convergence under the tilted measures permits
bounded tests of the phase and the remaining Schur variables. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem eventually_finite_and_integrable_scalarError_underDensity
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (d : ∀ n,Ω n→ℝ≥0∞) (hd : ∀ n,Measurable (d n))
    (f : ∀ n,Ω n→ℂ) (hf : ∀ n,Measurable (f n)) (c : ℂ)
    {B C : ℝ≥0∞} (hB : B≠⊤) (hC : C≠⊤)
    (hD : ∀ᶠ n in atTop,(∫⁻ x,(d n x)^2 ∂μ n)≤B)
    (hMom : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (‖f n x-c‖^2) ∂(μ n).withDensity (d n))≤C) :
    ∀ᶠ n in atTop,((μ n).withDensity (d n)) univ≠⊤ ∧
      Integrable (fun x ↦ f n x-c) ((μ n).withDensity (d n)) := by
  filter_upwards [hD,hMom] with n hd₂ hf₂
  let ν := (μ n).withDensity (d n)
  have hM := withDensity_apply_le_lintegral_sq_mul_measure_sqrt (μ n) (hd n) MeasurableSet.univ
  rw [measure_univ (μ:=μ n),ENNReal.one_rpow,mul_one] at hM
  have hm : ν univ<⊤ := (hM.trans (ENNReal.rpow_le_rpow hd₂ (by norm_num))).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))
  let : IsFiniteMeasure ν := ⟨hm⟩
  have hf' : Measurable (fun x ↦ f n x-c) := (hf n).sub_const c
  have hSq : Integrable (fun x ↦ ‖f n x-c‖^2) ν :=
    (integrable_nonneg_le_toReal_of_lintegral_ofReal_le (hf'.norm.pow_const 2)
      (fun _ ↦ sq_nonneg _) hC hf₂).1
  refine ⟨hm.ne,(hSq.add (integrable_const (1:ℝ))).mono' hf'.aestronglyMeasurable ?_⟩
  exact .of_forall fun x ↦ by
    change ‖f n x-c‖≤‖f n x-c‖^2+1
    nlinarith only [sq_nonneg (‖f n x-c‖-1/2)]

set_option maxHeartbeats 2300000 in
theorem tendsto_integral_sub_const_of_bounded_scalar_tests
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (f ψ : ∀ n,Ω n→ℂ) (c : ℂ)
    (hψ : ∀ n,Measurable (ψ n)) {P : ℝ} (hBound : ∀ n x,‖ψ n x‖≤P)
    (hInt : ∀ᶠ n in atTop,(μ n) univ≠⊤ ∧ Integrable (fun x ↦ f n x-c) (μ n))
    (hLimit : Tendsto (fun n ↦ ∫ x,‖f n x-c‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x,ψ n x*f n x ∂μ n)-c*(∫ x,ψ n x ∂μ n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have hRate : Tendsto (fun n ↦ P*(∫ x,‖f n x-c‖ ∂μ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul P
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
  filter_upwards [hInt] with n ⟨hFin,hF⟩
  let : IsFiniteMeasure (μ n) := ⟨lt_top_iff_ne_top.mpr hFin⟩
  let g (x : Ω n) := f n x-c
  have hIψ : Integrable (ψ n) (μ n) :=
    (integrable_const P).mono' (hψ n).aestronglyMeasurable (.of_forall (hBound n))
  have hψg : Integrable (fun x ↦ ψ n x*g x) (μ n) := by
    have hAg : AEStronglyMeasurable (fun x ↦ ψ n x*g x) (μ n) :=
      (hψ n).aestronglyMeasurable.mul hF.aestronglyMeasurable
    exact (hF.norm.const_mul P).mono' hAg (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound n x) (norm_nonneg _))
  have hEq (x : Ω n) : ψ n x*f n x=ψ n x*g x+c*ψ n x := by unfold g; ring
  have hDiff : (∫ x,ψ n x*f n x ∂μ n)-c*(∫ x,ψ n x ∂μ n)=(∫ x,ψ n x*g x ∂μ n) := by
    simp only [hEq,integral_add hψg (hIψ.const_mul c),integral_const_mul,add_sub_cancel_right]
  rw [hDiff]
  refine (norm_integral_le_integral_norm (fun x ↦ ψ n x*g x)).trans ?_
  have hP' : (∫ x,‖ψ n x*g x‖ ∂μ n)≤∫ x,P*‖g x‖ ∂μ n :=
    integral_mono hψg.norm (hF.norm.const_mul P) (fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound n x) (norm_nonneg _))
  rw [integral_const_mul] at hP'
  exact hP'

end NHBandPoisson
