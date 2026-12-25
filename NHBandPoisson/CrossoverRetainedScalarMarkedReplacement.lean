module

public import NHBandPoisson.CrossoverBulkScalarFactorBoundedTests
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantProbability

/-! A bounded test can replace a physical determinant by its sampled
counterpart inside an absolutely convergent retained scalar factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem tendsto_integral_crossoverRetainedScalarMarkedTest_sub_zero
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) {B : ℝ≥0∞} (hB : B≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤B)
    (A : ∀ n,Set (Ω n)) (hA : ∀ n,MeasurableSet (A n))
    (S : ∀ n,Ω n→ℂ) (c : ℂ)
    (hI : ∀ᶠ n in atTop,μ n univ≠⊤ ∧ Integrable (fun x ↦ (A n).indicator (S n) x-c) (μ n))
    (hS : Tendsto (fun n ↦ ∫ x,‖(A n).indicator (S n) x-c‖ ∂μ n) atTop (𝓝 0))
    (D E w : ∀ n,Ω n→ℂ) (hD : ∀ n,Measurable (D n)) (hE : ∀ n,Measurable (E n))
    (hw : ∀ n,Measurable (w n)) {C : ℝ} (hC : 0≤C) (hW : ∀ n x,‖w n x‖≤C)
    (hClose : ∀ ε>0,Tendsto (fun n ↦ μ n {x | x∈A n ∧ ε<‖D n x-E n x‖}) atTop (𝓝 0))
    (f : ℂ→ᵇℂ) (hf : UniformContinuous f) :
    Tendsto (fun n ↦ (∫ x,(w n x*f (D n x))*(A n).indicator (S n) x ∂μ n)-
      (∫ x,(w n x*f (E n x))*(A n).indicator (S n) x ∂μ n)) atTop (𝓝 0) := by
  let μA n := (μ n).restrict (A n)
  have hClose' : ∀ ε>0,Tendsto (fun n ↦ μA n {x | ε<‖D n x-E n x‖}) atTop (𝓝 0) := by
    intro ε hε
    refine (hClose ε hε).congr fun n ↦ ?_
    have hMeas : MeasurableSet {x | ε<‖D n x-E n x‖} :=
      measurableSet_lt measurable_const ((hD n).sub (hE n)).norm
    rw [show μA n {x | ε<‖D n x-E n x‖}=
      μ n ({x | ε<‖D n x-E n x‖} ∩ A n) from Measure.restrict_apply hMeas]
    congr 1
    ext x
    exact and_comm
  have hReplace := tendsto_integral_crossoverUniformlyContinuousMarkedTest_sub_zero μA hB
    (hMass.mono fun n hn ↦ (Measure.restrict_le_self univ).trans hn)
    D E w hD hE hw hClose' hC (.of_forall hW) f hf
  let U n (x : Ω n) := w n x*f (D n x)
  let V n (x : Ω n) := w n x*f (E n x)
  let g n (x : Ω n) := (A n).indicator (fun x ↦ U n x-V n x) x
  have hU n : Measurable (U n) := (hw n).mul (f.continuous.measurable.comp (hD n))
  have hV n : Measurable (V n) := (hw n).mul (f.continuous.measurable.comp (hE n))
  have hg n : Measurable (g n) := ((hU n).sub (hV n)).indicator (hA n)
  have hUB n x : ‖U n x‖≤C*‖f‖ := by
    rw [show U n x=w n x*f (D n x) from rfl,norm_mul]
    exact mul_le_mul (hW n x) (f.norm_coe_le_norm _) (norm_nonneg _) hC
  have hVB n x : ‖V n x‖≤C*‖f‖ := by
    rw [show V n x=w n x*f (E n x) from rfl,norm_mul]
    exact mul_le_mul (hW n x) (f.norm_coe_le_norm _) (norm_nonneg _) hC
  have hgB n x : ‖g n x‖≤2*(C*‖f‖) := by
    change ‖(A n).indicator (fun x ↦ U n x-V n x) x‖≤_
    by_cases hx : x∈A n
    · rw [indicator_of_mem hx]
      exact (norm_sub_le _ _).trans ((add_le_add (hUB n x) (hVB n x)).trans_eq (by ring))
    · rw [indicator_of_notMem hx,norm_zero]
      positivity
  have hG : Tendsto (fun n ↦ ∫ x,g n x ∂μ n) atTop (𝓝 0) := by
    refine hReplace.congr' ?_
    filter_upwards [hI] with n hn
    let : IsFiniteMeasure (μ n) := ⟨hn.1.lt_top⟩
    have hIntU : Integrable (U n) (μA n) :=
      (integrable_const (C*‖f‖)).mono' (hU n).aestronglyMeasurable (.of_forall (hUB n))
    have hIntV : Integrable (V n) (μA n) :=
      (integrable_const (C*‖f‖)).mono' (hV n).aestronglyMeasurable (.of_forall (hVB n))
    change (∫ x,U n x ∂μA n)-(∫ x,V n x ∂μA n)=∫ x,g n x ∂μ n
    rw [← integral_sub hIntU hIntV,integral_indicator (hA n)]
  have hScalar := tendsto_integral_sub_const_of_bounded_scalar_tests μ
    (fun n ↦ (A n).indicator (S n)) g c hg hgB hI hS
  have h := hScalar.add (hG.const_mul c)
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hI] with n hn
  let : IsFiniteMeasure (μ n) := ⟨hn.1.lt_top⟩
  let s := (A n).indicator (S n)
  have hIntS : Integrable s (μ n) := by
    have hi := hn.2.add (integrable_const c)
    have heq : (fun x ↦ (A n).indicator (S n) x-c)+(fun _ ↦ c)=s :=
      funext fun x ↦ sub_add_cancel _ _
    rwa [heq] at hi
  have hUS : Integrable (fun x ↦ U n x*s x) (μ n) :=
    (hIntS.norm.const_mul (C*‖f‖)).mono'
      ((hU n).aestronglyMeasurable.mul hIntS.aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hUB n x) (norm_nonneg _))
  have hVS : Integrable (fun x ↦ V n x*s x) (μ n) :=
    (hIntS.norm.const_mul (C*‖f‖)).mono'
      ((hV n).aestronglyMeasurable.mul hIntS.aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hVB n x) (norm_nonneg _))
  change (∫ x,g n x*s x ∂μ n)-c*(∫ x,g n x ∂μ n)+c*(∫ x,g n x ∂μ n)=
    (∫ x,U n x*s x ∂μ n)-(∫ x,V n x*s x ∂μ n)
  rw [sub_add_cancel,← integral_sub hUS hVS]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change g n x*s x=U n x*s x-V n x*s x
    rw [← sub_mul]
    by_cases hx : x∈A n
    · change (A n).indicator (fun x ↦ U n x-V n x) x*s x=(U n x-V n x)*s x
      rw [indicator_of_mem hx]
    · rw [show s x=0 from indicator_of_notMem hx _,mul_zero,mul_zero]

end NHBandPoisson
