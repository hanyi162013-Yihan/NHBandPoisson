module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform event probability errors control bounded nonnegative
observables by the layer-cake formula. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem abs_integral_unitInterval_sub_le_of_eventVariation
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X→ℝ} (hf : Measurable f) (hf₀ : ∀ x,0≤f x) (hf₁ : ∀ x,f x≤1)
    {d : ℝ} (h : ∀ S : Set X,MeasurableSet S→|μ.real S-ν.real S|≤d) :
    |(∫ x,f x ∂μ)-(∫ x,f x ∂ν)|≤d := by
  let A (t : ℝ) := {x | t≤f x}
  let D := Ioc (0:ℝ) 1
  have hI (m : Measure X) [IsProbabilityMeasure m] : Integrable f m :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf₀ x)]
      exact hf₁ x)
  have hLev (m : Measure X) [IsProbabilityMeasure m] : Measurable (fun t ↦ m.real (A t)) := by
    let S : Set (ℝ×X) := {p | p.1≤f p.2}
    have hS : MeasurableSet S := measurableSet_le measurable_fst (hf.comp measurable_snd)
    exact (measurable_measure_prodMk_left (ν:=m) hS).ennreal_toReal
  have hD : (volume : Measure ℝ) D=1 := by simp [D,Real.volume_Ioc]
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict D) := isFiniteMeasure_restrict.mpr (by simp [hD])
  have hLI (m : Measure X) [IsProbabilityMeasure m] :
      IntegrableOn (fun t ↦ m.real (A t)) D (volume : Measure ℝ) :=
    Integrable.of_bound (hLev m).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (measureReal_nonneg : 0≤m.real (A t))]
      exact measureReal_le_one)
  have he (m : Measure X) [IsProbabilityMeasure m] :
      (∫ x,f x ∂m)=∫ t in D,m.real (A t) :=
    (hI m).integral_eq_integral_Ioc_meas_le (ae_of_all _ hf₀) (ae_of_all _ hf₁)
  rw [he μ,he ν,← integral_sub (hLI μ) (hLI ν),← Real.norm_eq_abs]
  have hd : (∫ t in D,d)=d := by rw [setIntegral_const,smul_eq_mul,measureReal_def,hD,ENNReal.toReal_one,one_mul]
  rw [← hd]
  apply norm_integral_le_of_norm_le (integrable_const d)
  apply ae_of_all
  intro t
  change ‖μ.real (A t)-ν.real (A t)‖≤d
  rw [Real.norm_eq_abs]
  exact h _ (measurableSet_le measurable_const hf)

theorem tendstoUniformlyOn_unitIntervalIntegral_of_eventVariation
    {Z X : Type*} [MeasurableSpace X] {K : Set Z}
    (P : ℕ→Z→Measure X) [∀ n z,IsProbabilityMeasure (P n z)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (h : TendstoUniformlyOn (fun n (p : Z×Set X) ↦ (P n p.1).real p.2)
      (fun p ↦ Q.real p.2) atTop (K×ˢuniv))
    {f : X→ℝ} (hf : Measurable f) (hf₀ : ∀ x,0≤f x) (hf₁ : ∀ x,f x≤1) :
    TendstoUniformlyOn (fun n z ↦ ∫ x,f x ∂P n z) (fun _ ↦ ∫ x,f x ∂Q) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity)] with n hn z hz
  have hS (S : Set X) : |(P n z).real S-Q.real S|≤ε/2 := by
    have he := hn (z,S) (show (z,S)∈K×ˢuniv from ⟨hz,mem_univ _⟩)
    rw [dist_comm,Real.dist_eq] at he
    exact he.le
  rw [dist_comm,Real.dist_eq]
  exact (abs_integral_unitInterval_sub_le_of_eventVariation (P n z) Q hf hf₀ hf₁
    (fun S _ ↦ hS S)).trans_lt (by linarith)

end NHBandPoisson
