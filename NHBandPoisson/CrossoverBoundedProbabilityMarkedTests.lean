module

public import NHBandPoisson.CrossoverBoundedTubeMarkedReplacement
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A bounded continuous test of a convergent determinant can be
replaced by its limit inside a bounded marked integral. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 5000000 in
theorem tendsto_integral_crossoverBoundedMarkedTest_of_probability
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) {B : ℝ≥0∞} (hB : B≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤B)
    (D w : ∀ n,Ω n→ℂ) (hD : ∀ n,Measurable (D n)) (hw : ∀ n,Measurable (w n))
    (c : ℂ) (hDlim : ∀ e>0,Tendsto (fun n ↦ μ n {x | e<‖D n x-c‖}) atTop (𝓝 0))
    {C : ℝ} (hC : 0≤C) (hW : ∀ᶠ n in atTop,∀ x,‖w n x‖≤C)
    (f : ℂ→ᵇℂ) {a : ℂ} (hTest : Tendsto (fun n ↦ ∫ x,w n x ∂μ n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ∫ x,w n x*f (D n x) ∂μ n) atTop (𝓝 (f c*a)) := by
  let d n (x : Ω n) := f (D n x)
  let E (n : ℕ) : Set (Ω n) := univ
  have hd (n : ℕ) : Measurable (d n) := f.continuous.measurable.comp (hD n)
  have hProb : ∀ e>0,Tendsto (fun n ↦ μ n {x | e<‖d n x-f c‖}) atTop (𝓝 0) := by
    intro e he
    obtain ⟨ε,hε,hNear⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt e he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hDlim (ε/2) (half_pos hε))
      (.of_forall fun _ ↦ zero_le)
    refine .of_forall fun n ↦ measure_mono ?_
    intro x hx
    by_contra hb
    have hdist : dist (D n x) c<ε := by
      rw [dist_eq_norm]
      exact (le_of_not_gt hb).trans_lt (half_lt_self hε)
    have h := hNear hdist
    exact (not_lt_of_ge ((by simpa only [dist_eq_norm] using h : ‖d n x-f c‖<e)).le) hx
  have hMass' : ∀ᶠ n in atTop,μ n univ≤ENNReal.ofReal B.toReal := by
    simpa only [ENNReal.ofReal_toReal hB] using hMass
  have hError := tendsto_lintegral_crossoverBoundedTubeNormError_zero μ d hd E
    (fun _ ↦ MeasurableSet.univ) (f c) ENNReal.toReal_nonneg (norm_nonneg f) hMass'
    (.of_forall fun n x _ ↦ f.norm_coe_le_norm (D n x)) hProb
  have hInt : ∀ᶠ n in atTop,IntegrableOn (fun x ↦ w n x*d n x) (E n) (μ n) ∧
      IntegrableOn (fun x ↦ w n x*f c) (E n) (μ n) := by
    filter_upwards [hMass,hW] with n hn hBn
    have hFin : μ n (E n)≠⊤ := ne_of_lt (hn.trans_lt hB.lt_top)
    constructor
    · refine Measure.integrableOn_of_bounded (M:=C*‖f‖) hFin ((hw n).mul (hd n)).aestronglyMeasurable ?_
      exact .of_forall fun x ↦ (norm_mul _ _).trans_le
        (mul_le_mul (hBn x) (f.norm_coe_le_norm _) (norm_nonneg _) hC)
    · refine Measure.integrableOn_of_bounded (M:=C*‖f c‖) hFin ((hw n).mul_const _).aestronglyMeasurable ?_
      exact .of_forall fun x ↦ (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hBn x) (norm_nonneg _))
  have hCompare := tendsto_setIntegral_crossoverBoundedTube_marked_sub_zero μ E
    (fun _ ↦ MeasurableSet.univ) w d (fun _ _ ↦ f c) hC (hW.mono fun _ h x _ ↦ h x) hInt hError
  have hMain : Tendsto (fun n ↦ ∫ x,w n x*f c ∂μ n) atTop (𝓝 (f c*a)) := by
    refine (hTest.const_mul (f c)).congr fun n ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  have h := hCompare.add hMain
  simp only [zero_add] at h
  refine h.congr fun n ↦ ?_
  change (∫ x in univ,w n x*d n x ∂μ n)-(∫ x in univ,w n x*f c ∂μ n)+
    (∫ x,w n x*f c ∂μ n)=_
  rw [Measure.restrict_univ,sub_add_cancel]

end NHBandPoisson
