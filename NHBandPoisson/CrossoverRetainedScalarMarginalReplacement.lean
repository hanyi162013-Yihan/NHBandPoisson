module

public import NHBandPoisson.CrossoverBulkScalarFactorBoundedTests
public import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded insertion can be replaced inside a retained scalar
integral using absolute mean convergence on its own marginal. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_crossoverRetainedScalar_mul_error_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (S w : ∀ n,Ω n→ℂ) (c : ℂ)
    (hS : ∀ᶠ n in atTop,(μ n) univ≠⊤ ∧ Integrable (fun z ↦ S n z-c) (μ n))
    (hErr : Tendsto (fun n ↦ ∫ z,‖S n z-c‖ ∂μ n) atTop (𝓝 0))
    (hw : ∀ n,Measurable (w n)) {C : ℝ} (hW : ∀ n z,‖w n z‖≤C)
    (hWmean : Tendsto (fun n ↦ ∫ z,‖w n z‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,w n z*S n z ∂μ n) atTop (𝓝 0) := by
  have hWlim : Tendsto (fun n ↦ ∫ z,w n z ∂μ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall fun n ↦ norm_integral_le_integral_norm (w n)) hWmean
  have h := (tendsto_integral_sub_const_of_bounded_scalar_tests μ S w c hw hW hS hErr).add
    (hWlim.const_mul c)
  simpa only [mul_zero,sub_add_cancel,zero_add] using h

set_option maxHeartbeats 5200000 in
theorem tendsto_integral_crossoverRetainedScalar_mul_marginalError_zero
    {Ω X : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSpace (X n)]
    (μ : ∀ n,Measure (Ω n)) (ν : ∀ n,Measure (X n)) [∀ n,SFinite (ν n)]
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,μ n univ≤B)
    (S w : ∀ n,Ω n×X n→ℂ) (c : ℂ)
    (hS : ∀ᶠ n in atTop,((μ n).prod (ν n)) univ≠⊤ ∧
      Integrable (fun z ↦ S n z-c) ((μ n).prod (ν n)))
    (hErr : Tendsto (fun n ↦ ∫ z,‖S n z-c‖ ∂(μ n).prod (ν n)) atTop (𝓝 0))
    (hw : ∀ n,Measurable (w n)) {C : ℝ} (hC : 0≤C) (hW : ∀ n z,‖w n z‖≤C)
    (F : ∀ n,X n→ℂ) (hF : ∀ n,Measurable (F n))
    {D : ℝ} (hFD : ∀ n x,‖F n x‖≤D)
    (hν : ∀ᶠ n in atTop,ν n univ<⊤)
    (hFmean : Tendsto (fun n ↦ ∫ x,‖F n x‖ ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,(w n z*F n z.2)*S n z ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  let P n := (μ n).prod (ν n)
  let g n (z : Ω n×X n) := w n z*F n z.2
  have hg n : Measurable (g n) := (hw n).mul ((hF n).comp measurable_snd)
  have hgB n z : ‖g n z‖≤C*D := by
    change ‖w n z*F n z.2‖≤C*D
    rw [norm_mul]
    exact mul_le_mul (hW n z) (hFD n z.2) (norm_nonneg _) hC
  have hDiff := tendsto_integral_sub_const_of_bounded_scalar_tests P S g c hg hgB hS hErr
  have hG : Tendsto (fun n ↦ ∫ z,g n z ∂P n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hLim : Tendsto (fun n ↦ (B.toReal*C)*(∫ x,‖F n x‖ ∂ν n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hFmean.const_mul (B.toReal*C)
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
    filter_upwards [hMass,hν] with n hn hnν
    let : IsFiniteMeasure (μ n) := ⟨hn.trans_lt hB.lt_top⟩
    let : IsFiniteMeasure (ν n) := ⟨hnν⟩
    let R (z : Ω n×X n) : ℝ := C*‖F n z.2‖
    have hR : Integrable R (P n) := by
      have hf : Integrable (fun x ↦ ‖F n x‖) (ν n) :=
        (integrable_const D).mono' ((hF n).norm).aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hFD n x)
      exact (hf.comp_snd (μ n)).const_mul C
    have hB₀ : (μ n).real univ≤B.toReal := ENNReal.toReal_mono hB hn
    have hNonneg : 0≤∫ x,‖F n x‖ ∂ν n := integral_nonneg fun _ ↦ norm_nonneg _
    have hR₀ : (∫ z,R z ∂P n)=(μ n).real univ*(C*(∫ x,‖F n x‖ ∂ν n)) := by
      have h := integral_prod_mul (μ:=μ n) (ν:=ν n) (fun _ ↦ (1:ℝ)) (fun x ↦ C*‖F n x‖)
      simpa only [P,R,one_mul,integral_const,smul_eq_mul,mul_one,integral_const_mul] using h
    calc
      ‖∫ z,g n z ∂P n‖ ≤ ∫ z,R z ∂P n := by
        apply norm_integral_le_of_norm_le hR
        exact .of_forall fun z ↦ by
          change ‖w n z*F n z.2‖≤C*‖F n z.2‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hW n z) (norm_nonneg _)
      _ = (μ n).real univ*(C*(∫ x,‖F n x‖ ∂ν n)) := hR₀
      _ ≤ (B.toReal*C)*(∫ x,‖F n x‖ ∂ν n) :=
        (mul_le_mul_of_nonneg_right hB₀ (mul_nonneg hC hNonneg)).trans_eq (by ring)
  have h := hDiff.add (hG.const_mul c)
  simpa only [mul_zero,sub_add_cancel,zero_add] using h

end NHBandPoisson
