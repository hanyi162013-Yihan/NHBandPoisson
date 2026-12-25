module

public import NHBandPoisson.CrossoverConeActualEndpointTangentTV
public import NHBandPoisson.CrossoverConeActualEulerFourthBound
public import NHBandPoisson.CrossoverConeCoupledTangentMoment

/-! A coupling to the standard Gaussian gives mean-square convergence
of the normalized actual Euler coordinates. -/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
abbrev crossoverConeStandardEulerGaussian (k : ℕ) : ProbabilityMeasure E[k] :=
  ⟨stdGaussian E[k],inferInstance⟩

theorem exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_gaussian_coupling (k : ℕ) :
    ∃ π : ℝ → ProbabilityMeasure (E[k+1] × E[k+1]),
      (∀ t, (π t).map Prod.fst = crossoverFreeWeylNormalizedEulerCoordinateLaw t k) ∧
      (∀ t, (π t).map Prod.snd = crossoverConeStandardEulerGaussian (k+1)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),
        MemLp (fun p : E[k+1] × E[k+1] ↦ p.1-p.2) 4 (π t : Measure (E[k+1] × E[k+1]))) ∧
      Tendsto (fun t ↦ ∫ p : E[k+1] × E[k+1], ‖p.1-p.2‖^2 ∂(π t : Measure (E[k+1] × E[k+1])))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let μ (t : ℝ) := crossoverFreeWeylNormalizedEulerCoordinateLaw t k
  let γ : ProbabilityMeasure E[k+1] := crossoverConeStandardEulerGaussian (k+1)
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  have hγ : MemLp (id : E[k+1] → E[k+1]) 4 (γ : Measure E[k+1]) := by
    change MemLp id 4 (stdGaussian E[k+1])
    exact IsGaussian.memLp_id _ _ (by norm_num)
  let g := ∫ x : E[k+1], ‖x‖^4 ∂(γ : Measure E[k+1])
  have hC (t : Ioc (0:ℝ) 1) :
      ∃ P : ProbabilityMeasure (E[k+1] × E[k+1]),
        P.map Prod.fst = μ t ∧ P.map Prod.snd = γ ∧
        MemLp (fun p : E[k+1] × E[k+1] ↦ p.1-p.2) 4 (P : Measure (E[k+1] × E[k+1])) ∧
        (∫ p : E[k+1] × E[k+1], ‖p.1-p.2‖^2 ∂(P : Measure (E[k+1] × E[k+1]))) ≤
          Real.sqrt (8*(B+g)) * Real.sqrt (tvDist (μ t : Measure E[k+1]) γ/2) := by
    obtain ⟨hM,hU⟩ := hB t.2.1 t.2.2
    obtain ⟨P,hP₁,hP₂,hP,hBound⟩ :=
      exists_probabilityMeasure_coupling_integral_sub_sq_le_tvDist (μ t) γ hM hγ
    refine ⟨P,hP₁,hP₂,hP,hBound.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hU])) (Real.sqrt_nonneg _)
  let π (t : ℝ) : ProbabilityMeasure (E[k+1] × E[k+1]) :=
    if ht : t ∈ Ioc (0:ℝ) 1 then (hC ⟨t,ht⟩).choose else (μ t).prod γ
  have hπ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) := (hC ⟨t,ht⟩).choose_spec
  have hF (t : ℝ) : (π t).map Prod.fst = μ t := by
    unfold π
    split
    · exact (hπ t ‹_›).1
    · apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_fst_prod,
        measure_univ,one_smul]
  have hS (t : ℝ) : (π t).map Prod.snd = γ := by
    unfold π
    split
    · exact (hπ t ‹_›).2.1
    · apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_snd_prod,
        measure_univ,one_smul]
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht' using ⟨ht,ht'.le⟩
  refine ⟨π,hF,hS,?_,?_⟩
  · filter_upwards [ht₀] with t ht
    simpa only [π,dite_eq_left ht] using (hπ t ht).2.2.1
  · have hTV := (tendsto_tvDist_crossoverFreeWeylNormalizedEulerCoordinateLaw k).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    change Tendsto (fun t ↦ tvDist (μ t : Measure E[k+1]) γ) (𝓝[>] (0:ℝ)) (𝓝 0) at hTV
    have hTV' : Tendsto (fun t ↦ tvDist (μ t : Measure E[k+1]) γ/2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_div] using hTV.div_const (2:ℝ)
    have hT := ((Real.continuous_sqrt.tendsto (0:ℝ)).comp hTV').const_mul
      (Real.sqrt (8*(B+g)))
    simp only [Real.sqrt_zero,mul_zero,Function.comp_def] at hT
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) _ hT
    filter_upwards [ht₀] with t ht
    simpa only [π,dite_eq_left ht] using (hπ t ht).2.2.2

end NHBandPoisson
