module

public import NHBandPoisson.CrossoverCompactPressureTransfer
public import NHBandPoisson.CrossoverBridgeConvergenceInProbability

/-! A continuous cutoff that equals one with high probability is
compatible with the compact exp-weight and the Gaussian phase limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverCompactCutoffGaussianWeightedTest
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : ∀ n,ProbabilityMeasure (Ω n)) (Y : ∀ n,Ω n→X) (θ φ Z : ∀ n,Ω n→ℝ)
    (hY : ∀ n,Measurable (Y n)) (hθ : ∀ n,Measurable (θ n)) (hφ : ∀ n,Measurable (φ n))
    (hZ : ∀ n,Measurable (Z n)) (cut : ∀ n,Ω n→ℝ) (hCut : ∀ n,Measurable (cut n))
    (hRange : ∀ n x,cut n x∈Set.Icc (0:ℝ) 1)
    (A : ∀ n,Set (Ω n))
    (hSupport : ∀ n x,0<cut n x → x∈A n)
    (hExit : Tendsto (fun n ↦ (P n:Measure (Ω n)).real {x | cut n x≠1}) atTop (𝓝 0))
    {c : ℝ}
    (hReal : CrossoverTendstoInProbability (fun n ↦ (P n:Measure (Ω n))) Z c)
    (hPhase : ∀ e>0,Tendsto (fun n ↦ (P n:Measure (Ω n)).real {x | e < |φ n x-θ n x| }) atTop (𝓝 0))
    {K : ℝ} (hK : 0≤K)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ((A n).indicator (Real.exp ∘ Z n) x)^2) (P n:Measure (Ω n)) ∧
      (∫ x,((A n).indicator (Real.exp ∘ Z n) x)^2 ∂(P n:Measure (Ω n)))≤K)
    (σ : ℝ≥0) {τ : ℝ} (hτ : 0≤τ) (Q : ProbabilityMeasure X)
    (hJoint : Tendsto (fun n ↦ (P n).map (fun x ↦ (θ n x,Y n x))) atTop
      (𝓝 (((zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ Real.sqrt τ*z)).prod Q)))
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦ ∫ x,(cut n x:ℂ)*((Real.exp (Z n x):ℂ)*compactPhaseCharacter 1 (φ n x))*f (Y n x)
      ∂(P n:Measure (Ω n)))
      atTop (𝓝 ((Real.exp (c-τ*(σ:ℝ)/2):ℂ)*(∫ x,f x ∂(Q:Measure X)))) := by
  let μ n := (P n:Measure (Ω n))
  let D n : Set (Ω n) := {x | 0<cut n x}
  let E n : Set (Ω n) := {x | cut n x≠1}
  let U n (x : Ω n) := Z n x+Real.log (cut n x)
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_lt measurable_const (hCut n)
  have hU (n : ℕ) : Measurable (U n) := (hZ n).add (Real.measurable_log.comp (hCut n))
  have hBad : Tendsto (fun n ↦ (μ n).real (D n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hExit
    exact Eventually.of_forall fun n ↦ measureReal_mono (μ:=μ n)
      (fun x hx h ↦ hx (show 0<cut n x by rw [h]; exact zero_lt_one)) (measure_ne_top _ _)
  have hRealU : CrossoverTendstoInProbability μ U c := by
    refine hReal.congr_off E hExit (Eventually.of_forall fun n x hx ↦ ?_)
    have hx' : cut n x=1 := not_ne_iff.mp hx
    simp only [U,hx',Real.log_one,add_zero]
  let V n := (D n).indicator (Real.exp ∘ U n)
  let W n := (A n).indicator (Real.exp ∘ Z n)
  have hV (n : ℕ) : Measurable (V n) := (hU n).exp.indicator (hD n)
  have hPoint (n : ℕ) (x : Ω n) : V n x=cut n x*Real.exp (Z n x) := by
    by_cases hx : x∈D n
    · simp only [V,Set.indicator_of_mem hx,Function.comp_apply,U,Real.exp_add,
        Real.exp_log (show 0<cut n x from hx),mul_comm]
    · have hx' : cut n x=0 := le_antisymm (le_of_not_gt hx) (hRange n x).1
      simp only [V,Set.indicator_of_notMem hx,hx',zero_mul]
  have hBound (n : ℕ) (x : Ω n) : (V n x)^2≤(W n x)^2 := by
    by_cases hx : x∈D n
    · rw [hPoint,show W n x=Real.exp (Z n x) from Set.indicator_of_mem (hSupport n x hx) _]
      exact pow_le_pow_left₀ (mul_nonneg (hRange n x).1 (Real.exp_nonneg _))
        (mul_le_of_le_one_left (Real.exp_nonneg _) (hRange n x).2) 2
    · simpa only [V,Set.indicator_of_notMem hx,zero_pow (by decide : (2:ℕ)≠0)] using sq_nonneg (W n x)
  have hSqU : ∀ᶠ n in atTop,Integrable (fun x ↦ (V n x)^2) (μ n) ∧
      (∫ x,(V n x)^2 ∂μ n)≤K := by
    filter_upwards [hSq] with n hn
    have hI : Integrable (fun x ↦ (V n x)^2) (μ n) :=
      hn.1.mono' ((hV n).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBound n x)
    exact ⟨hI,(integral_mono hI hn.1 (hBound n)).trans hn.2⟩
  have h := tendsto_crossoverCompactClippedGaussianWeightedTest P Y θ φ U hY hθ hφ hU
    D hD hBad hRealU hPhase hK hSqU σ hτ Q hJoint f
  refine h.congr fun n ↦ ?_
  rw [← integral_indicator (hD n)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    by_cases hx : x∈D n
    · rw [Set.indicator_of_mem hx]
      dsimp only [U]
      rw [Real.exp_add,Real.exp_log (show 0<cut n x from hx),Complex.ofReal_mul]
      ring
    · have hx' : cut n x=0 := le_antisymm (le_of_not_gt hx) (hRange n x).1
      simp only [Set.indicator_of_notMem hx,hx',Complex.ofReal_zero,zero_mul]

end NHBandPoisson
