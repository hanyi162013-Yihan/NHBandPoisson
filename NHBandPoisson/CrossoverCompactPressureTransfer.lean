module

public import NHBandPoisson.CompactPhaseCharacteristicLimit
public import NHBandPoisson.CrossoverCompactWeightedTestLimit
public import NHBandPoisson.WeightedGaussianSums

/-! The Gaussian phase and a deterministic real log-amplitude give
an explicit exponential normalizer for compact path tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

theorem integral_crossoverCompactGaussianPhase (σ : ℝ≥0) {τ : ℝ} (hτ : 0≤τ) :
    let G := (zeroMeanGaussianLaw σ).map (fun s : ℝ ↦ Real.sqrt τ*s)
    (∫ s,compactPhaseCharacter 1 s ∂(G:Measure ℝ))=(Real.exp (-τ*(σ:ℝ)/2):ℂ) := by
  intro G
  have hId : G.map id=G := ProbabilityMeasure.toMeasure_injective Measure.map_id
  change (∫ s,compactPhaseCharacter 1 (id s) ∂(G:Measure ℝ))=_
  rw [← charFun_probabilityMeasure_map_compactPhaseCharacter G (F:=id) measurable_id 1,hId]
  change charFun ((gaussianReal 0 σ).map (fun s : ℝ ↦ Real.sqrt τ*s)) 1=_
  rw [charFun_map_mul,charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  norm_num only [Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_one,mul_zero,zero_mul,
    zero_sub,one_mul,mul_one]
  rw [← Complex.ofReal_pow,Real.sq_sqrt hτ]
  push_cast
  ring

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverCompactClippedGaussianWeightedTest
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : ∀ n,ProbabilityMeasure (Ω n)) (Y : ∀ n,Ω n→X) (θ φ Z : ∀ n,Ω n→ℝ)
    (hY : ∀ n,Measurable (Y n)) (hθ : ∀ n,Measurable (θ n)) (hφ : ∀ n,Measurable (φ n))
    (hZ : ∀ n,Measurable (Z n))
    (A : ∀ n,Set (Ω n)) (hA : ∀ n,MeasurableSet (A n))
    (hExit : Tendsto (fun n ↦ (P n:Measure (Ω n)).real (A n)ᶜ) atTop (𝓝 0))
    {c : ℝ}
    (hReal : ∀ e>0,Tendsto (fun n ↦ (P n:Measure (Ω n)).real {x | e < |Z n x-c| }) atTop (𝓝 0))
    (hPhase : ∀ e>0,Tendsto (fun n ↦ (P n:Measure (Ω n)).real {x | e < |φ n x-θ n x| }) atTop (𝓝 0))
    {K : ℝ} (hK : 0≤K)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ((A n).indicator (Real.exp ∘ Z n) x)^2) (P n:Measure (Ω n)) ∧
      (∫ x,((A n).indicator (Real.exp ∘ Z n) x)^2 ∂(P n:Measure (Ω n)))≤K)
    (σ : ℝ≥0) {τ : ℝ} (hτ : 0≤τ) (Q : ProbabilityMeasure X)
    (hJoint : Tendsto (fun n ↦ (P n).map (fun x ↦ (θ n x,Y n x))) atTop
      (𝓝 (((zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ Real.sqrt τ*z)).prod Q)))
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦ ∫ x in A n,((Real.exp (Z n x):ℝ):ℂ)*compactPhaseCharacter 1 (φ n x)*f (Y n x)
      ∂(P n:Measure (Ω n)))
      atTop (𝓝 ((Real.exp (c-τ*(σ:ℝ)/2):ℂ)*(∫ x,f x ∂(Q:Measure X)))) := by
  let μ n := (P n:Measure (Ω n))
  let G := (zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ Real.sqrt τ*z)
  let w n := (A n).indicator (Real.exp ∘ Z n)
  have hw (n : ℕ) : Measurable (w n) := (hZ n).exp.indicator (hA n)
  have hW : ∀ᶠ n in atTop,Integrable (w n) (μ n) := by
    filter_upwards [hSq] with n hn
    have hLp : MemLp (w n) 2 (μ n) := (memLp_two_iff_integrable_sq (hw n).aestronglyMeasurable).mpr hn.1
    exact hLp.integrable (by norm_num)
  have hAmp := tendsto_integral_abs_crossoverClippedExp_sub μ Z hZ A hA hExit hReal hK hSq
  have hP := tendsto_integral_norm_compactPhaseCharacter_sub_zero_of_probability μ θ φ hθ hφ hPhase
  have h := tendsto_crossoverCompactWeightedTest_of_mean_errors P Y θ φ w hY hθ hφ hw hW hAmp hP G Q hJoint f
  rw [show (∫ s,compactPhaseCharacter 1 s ∂(G:Measure ℝ))=(Real.exp (-τ*(σ:ℝ)/2):ℂ)
    from integral_crossoverCompactGaussianPhase σ hτ,← Complex.ofReal_mul,← Real.exp_add,
    show c+(-τ*(σ:ℝ)/2)=c-τ*(σ:ℝ)/2 by ring] at h
  refine h.congr fun n ↦ ?_
  rw [← integral_indicator (hA n)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    dsimp only [w]
    by_cases hx : x∈A n <;> simp [hx]

end NHBandPoisson
