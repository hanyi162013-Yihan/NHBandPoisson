module

public import NHBandPoisson.AlmostSureObservationLawComparison
public import NHBandPoisson.EventuallyEqualObservationLaws

/-! Division by the square root of an observed positive rate
preserves weak convergence up to the limiting deterministic scale. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem measurable_invSqrt_smul_observation {Ω X : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {F : Ω → X} {G : Ω → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun p ↦ (Real.sqrt (G p))⁻¹ • F p) :=
  ((Real.continuous_sqrt.measurable.comp hG).inv).smul hF

set_option maxHeartbeats 6000000 in
theorem tendsto_observationLaw_invSqrt_smul_of_ae_tendsto_rate {Ω X : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → X} {G : ℕ → Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) {c : ℝ} (hc : 0 < c)
    (hRate : ∀ᵐ p ∂μ, Tendsto (fun n ↦ G n p) atTop (𝓝 c))
    {Q : ProbabilityMeasure X}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (measurable_invSqrt_smul_observation (hF n) (hG n)))
      atTop (𝓝 (Q.map (fun x ↦ (Real.sqrt c)⁻¹ • x))) := by
  let J (x : X) := (x,c)
  let T (x : X × ℝ) := (Real.sqrt (max (c/2) x.2))⁻¹ • x.1
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hC : Continuous (fun x : X × ℝ ↦ Real.sqrt (max (c/2) x.2)) :=
    Real.continuous_sqrt.comp (continuous_const.max continuous_snd)
  have hC₀ (x : X × ℝ) : Real.sqrt (max (c/2) x.2) ≠ 0 :=
    (Real.sqrt_pos_of_pos ((half_pos hc).trans_le (le_max_left _ _))).ne'
  have hT : Continuous T := (hC.inv₀ hC₀).smul continuous_fst
  have hH n : Measurable (fun p ↦ T (F n p,G n p)) := hT.measurable.comp ((hF n).prodMk (hG n))
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_observationLaw_prod_of_ae_tendsto_const μ hF hG hRate hLaw)
  have hEquiv : (Q.map J).map T = Q.map (fun x ↦ (Real.sqrt c)⁻¹ • x) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q:Measure X).map J).map T = (Q:Measure X).map (fun x ↦ (Real.sqrt c)⁻¹ • x)
    rw [Measure.map_map hT.measurable hJ.measurable]
    congr 1
    funext x
    change (Real.sqrt (max (c/2) c))⁻¹ • x = _
    rw [max_eq_right (half_le_self hc.le)]
  rw [hEquiv] at h
  have h' : Tendsto (fun n ↦ observationLaw μ (hH n)) atTop (𝓝 (Q.map (fun x ↦ (Real.sqrt c)⁻¹ • x))) := by
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (F n p,G n p))).map T = μ.map (fun p ↦ T (F n p,G n p))
    rw [Measure.map_map hT.measurable ((hF n).prodMk (hG n))]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_eq μ hH
    (fun n ↦ measurable_invSqrt_smul_observation (hF n) (hG n)) ?_ h'
  filter_upwards [hRate] with p hp
  filter_upwards [hp.eventually (lt_mem_nhds (half_lt_self hc))] with n hn
  change (Real.sqrt (max (c/2) (G n p)))⁻¹ • F n p = (Real.sqrt (G n p))⁻¹ • F n p
  rw [max_eq_right hn.le]

theorem measurable_coord_invSqrt_smul_observation {Ω I X : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {F : Ω → I → X} {G : Ω → I → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun p i ↦ (Real.sqrt (G p i))⁻¹ • F p i) :=
  Measurable.of_eval fun i ↦ measurable_invSqrt_smul_observation
    ((measurable_pi_apply i).comp hF) ((measurable_pi_apply i).comp hG)

set_option maxHeartbeats 6000000 in
theorem tendsto_observationLaw_coord_invSqrt_smul_of_ae_tendsto_rate {Ω I X : Type*}
    [MeasurableSpace Ω] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → I → X} {G : ℕ → Ω → I → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) {c : ℝ} (hc : 0 < c)
    (hRate : ∀ᵐ p ∂μ, Tendsto (fun n ↦ G n p) atTop (𝓝 (fun _ ↦ c)))
    {Q : ProbabilityMeasure (I → X)}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (measurable_coord_invSqrt_smul_observation (hF n) (hG n)))
      atTop (𝓝 (Q.map (fun x i ↦ (Real.sqrt c)⁻¹ • x i))) := by
  let J (x : I → X) := (x,fun _ : I ↦ c)
  let T (x : (I → X) × (I → ℝ)) (i : I) := (Real.sqrt (max (c/2) (x.2 i)))⁻¹ • x.1 i
  have hJ : Continuous J := continuous_id.prodMk continuous_const
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    have h : Continuous (fun x : (I → X) × (I → ℝ) ↦ Real.sqrt (max (c/2) (x.2 i))) :=
      Real.continuous_sqrt.comp (continuous_const.max ((continuous_apply i).comp continuous_snd))
    exact (h.inv₀ (fun _ ↦ (Real.sqrt_pos_of_pos ((half_pos hc).trans_le (le_max_left _ _))).ne')).smul
      ((continuous_apply i).comp continuous_fst)
  have hH n : Measurable (fun p ↦ T (F n p,G n p)) := hT.measurable.comp ((hF n).prodMk (hG n))
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_observationLaw_prod_of_ae_tendsto_const μ hF hG hRate hLaw)
  have hEquiv : (Q.map J).map T = Q.map (fun x i ↦ (Real.sqrt c)⁻¹ • x i) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q:Measure (I → X)).map J).map T = (Q:Measure (I → X)).map (fun x i ↦ (Real.sqrt c)⁻¹ • x i)
    rw [Measure.map_map hT.measurable hJ.measurable]
    congr 1
    funext x i
    change (Real.sqrt (max (c/2) c))⁻¹ • x i = _
    rw [max_eq_right (half_le_self hc.le)]
  rw [hEquiv] at h
  have h' : Tendsto (fun n ↦ observationLaw μ (hH n)) atTop (𝓝 (Q.map (fun x i ↦ (Real.sqrt c)⁻¹ • x i))) := by
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (F n p,G n p))).map T = μ.map (fun p ↦ T (F n p,G n p))
    rw [Measure.map_map hT.measurable ((hF n).prodMk (hG n))]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_eq μ hH
    (fun n ↦ measurable_coord_invSqrt_smul_observation (hF n) (hG n)) ?_ h'
  filter_upwards [hRate] with p hp
  have hAll : ∀ᶠ n in atTop, ∀ i : I, c/2 < G n p i := eventually_all.mpr fun i ↦
    ((tendsto_pi_nhds.mp hp) i).eventually (lt_mem_nhds (half_lt_self hc))
  filter_upwards [hAll] with n hn
  funext i
  change (Real.sqrt (max (c/2) (G n p i)))⁻¹ • F n p i = (Real.sqrt (G n p i))⁻¹ • F n p i
  rw [max_eq_right (hn i).le]

theorem measurable_coord_invSqrt_mul_observation {Ω I : Type*}
    [MeasurableSpace Ω] {F G : Ω → I → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun p i ↦ (Real.sqrt (G p i))⁻¹*F p i) :=
  measurable_coord_invSqrt_smul_observation hF hG

set_option maxHeartbeats 6000000 in
theorem tendsto_observationLaw_coord_invSqrt_mul_of_ae_tendsto_rate {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : ℕ → Ω → I → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) {c : ℝ} (hc : 0 < c)
    (hRate : ∀ᵐ p ∂μ, Tendsto (fun n ↦ G n p) atTop (𝓝 (fun _ ↦ c)))
    {Q : ProbabilityMeasure (I → ℝ)}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (measurable_coord_invSqrt_mul_observation (hF n) (hG n)))
      atTop (𝓝 (Q.map (fun x i ↦ (Real.sqrt c)⁻¹*x i))) :=
  tendsto_observationLaw_coord_invSqrt_smul_of_ae_tendsto_rate μ hF hG hc hRate hLaw

theorem observedCount_invSqrt_mul_bridge_eq {N r : ℝ} (hN : 0 < N) (hr : 0 < r) (Y t : ℝ) :
    (Real.sqrt (N/r))⁻¹*((Y-t*N)/Real.sqrt r) = Real.sqrt N*(Y/N-t) := by
  have hSr : Real.sqrt r ≠ 0 := (Real.sqrt_pos_of_pos hr).ne'
  have hSN : Real.sqrt N ≠ 0 := (Real.sqrt_pos_of_pos hN).ne'
  rw [Real.sqrt_div hN.le,inv_div]
  calc
    _ = (Y-t*N)/Real.sqrt N := by field_simp
    _ = _ := by
      apply (div_eq_iff hSN).mpr
      rw [show Real.sqrt N*(Y/N-t)*Real.sqrt N = (Real.sqrt N)^2*(Y/N-t) by ring,Real.sq_sqrt hN.le]
      field_simp [hN.ne']

end NHBandPoisson
