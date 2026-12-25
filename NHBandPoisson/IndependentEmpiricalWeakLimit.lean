module

public import NHBandPoisson.IndependentBoundedAverages
public import NHBandPoisson.CompactTestLawConvergence
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.PiNat

/-! The empirical laws of independent observations converge almost
surely when their individual laws converge weakly to an inner regular law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def empiricalObservationLaw (x : ℕ → X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨(((n+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i∈Finset.range (n+1),Measure.dirac (x i), by
    constructor
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul,ENNReal.inv_mul_cancel]⟩

theorem integral_empiricalObservationLaw [MeasurableSingletonClass X] (x : ℕ → X) (n : ℕ) (f : X → ℝ) :
    (∫ p,f p ∂empiricalObservationLaw x n) = (((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),f (x i) := by
  change (∫ p,f p ∂((((n+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i∈Finset.range (n+1),Measure.dirac (x i)))=_
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ ↦ integrable_dirac enorm_lt_top)]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,integral_dirac]

def observationLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → X} (hf : Measurable f) :
    ProbabilityMeasure X :=
  ⟨μ.map f,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩

theorem ae_tendsto_integral_empiricalObservationLaw
    [TopologicalSpace X] [BorelSpace X] [T1Space X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ n,Measurable (Y n)) (hInd : iIndepFun Y μ)
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 Q))
    (f : BoundedContinuousFunction X ℝ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦ ∫ p,f p ∂empiricalObservationLaw (fun i ↦ Y i ω) n)
      atTop (𝓝 (∫ p,f p ∂Q)) := by
  let Z (i : ℕ) (ω : Ω) := f (Y i ω)
  have hZ (i : ℕ) : Measurable (Z i) := f.continuous.measurable.comp (hY i)
  have hI : iIndepFun Z μ := hInd.comp (fun _ ↦ f) (fun _ ↦ f.continuous.measurable)
  have hMean := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ f
  have hMap (n : ℕ) : (∫ p,f p ∂observationLaw μ (hY n))=∫ ω,Z n ω ∂μ :=
    integral_map (hY n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hMap] at hMean
  have hCes := hMean.cesaro.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ae_tendsto_centeredAverage_of_iIndepFun_norm_le μ Z hZ
    (show 0<‖f‖+1 by positivity) (fun _ _ ↦ (f.norm_coe_le_norm _).trans (by linarith)) hI] with ω hω
  have h := (hω.comp (tendsto_add_atTop_nat 1)).add hCes
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change centeredAverage μ Z (n+1) ω+(((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),(∫ x,Z i x ∂μ)=
    ∫ p,f p ∂empiricalObservationLaw (fun i ↦ Y i ω) n
  rw [integral_empiricalObservationLaw]
  unfold centeredAverage
  rw [Finset.sum_sub_distrib,div_eq_mul_inv]
  ring

set_option maxHeartbeats 1700000 in
theorem ae_tendsto_empiricalObservationLaw
    [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ n,Measurable (Y n)) (hInd : iIndepFun Y μ)
    {Q : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ observationLaw μ (hY n)) atTop (𝓝 Q))
    (hQInner : (Q : Measure X).InnerRegularWRT IsCompact IsOpen) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦ empiricalObservationLaw (fun i ↦ Y i ω) n) atTop (𝓝 Q) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=X)
  let K := ℕ → Set.Icc (0:ℝ) 1
  let D := TopologicalSpace.denseSeq C(K,ℝ)
  have hDense : DenseRange D := TopologicalSpace.denseRange_denseSeq C(K,ℝ)
  let G (j : ℕ) := (BoundedContinuousFunction.mkOfCompact (D j)).compContinuous ⟨e,he.continuous⟩
  have hObs (j : ℕ) : ∀ᵐ ω ∂μ,Tendsto
      (fun n ↦ ∫ p,D j (e p) ∂empiricalObservationLaw (fun i ↦ Y i ω) n) atTop (𝓝 (∫ p,D j (e p) ∂Q)) :=
    ae_tendsto_integral_empiricalObservationLaw μ Y hY hInd hQ (G j)
  filter_upwards [ae_all_iff.mpr hObs] with ω hω
  apply tendsto_of_compactEmbedding_integrals he hQInner
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hDense f (ε/3) (by positivity)
  have hf : ‖D j-f‖<ε/3 := by
    rw [← dist_eq_norm,dist_comm]
    exact hj
  let P n := empiricalObservationLaw (fun i ↦ Y i ω) n
  filter_upwards [(Metric.tendsto_nhds.mp (hω j)) (ε/3) (by positivity)] with n hn
  have h₁ := abs_integral_compactEmbedding_sub_le (P n) he.continuous f (D j)
  have h₂ := abs_integral_compactEmbedding_sub_le Q he.continuous (D j) f
  rw [norm_sub_rev] at h₁
  rw [Real.dist_eq] at hn ⊢
  exact ((abs_sub_le _ (∫ p,D j (e p) ∂P n) _).trans
    (add_le_add le_rfl (abs_sub_le _ (∫ p,D j (e p) ∂Q) _))).trans_lt (by linarith only [h₁,h₂,hf,hn])

end NHBandPoisson
