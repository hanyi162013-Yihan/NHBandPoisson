module

public import NHBandPoisson.CrossoverReturnWeightedLimit
public import NHBandPoisson.WeakProbabilityCouplingTail
public import NHBandPoisson.MarkedVaryingReadout

/-! A high-probability cutoff and a bounded second moment allow the
exact likelihood to weight the limiting path distribution. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6400000 in
theorem tendsto_crossoverClippedLikelihoodTest
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (Y : ∀ n, Ω n → X) (Z : ∀ n, Ω n → ℝ)
    (hY : ∀ n, Measurable (Y n)) (hZ : ∀ n, Measurable (Z n))
    (A : ∀ n, Set (Ω n)) (hA : ∀ n, MeasurableSet (A n))
    (hTail : Tendsto (fun n ↦ (μ n : Measure (Ω n)).real (A n)ᶜ) atTop (𝓝 0))
    (Q : ProbabilityMeasure X) (G : ProbabilityMeasure ℝ)
    (hLog : Tendsto (fun n ↦ (μ n).map (fun u ↦ (Z n u,Y n u))) atTop (𝓝 (G.prod Q)))
    {K : ℝ}
    (hSq : ∀ᶠ n in atTop, Integrable (fun u ↦ ((A n).indicator (fun x ↦ Real.exp (Z n x)) u)^2)
        (μ n : Measure (Ω n)) ∧
      (∫ u, ((A n).indicator (fun x ↦ Real.exp (Z n x)) u)^2 ∂(μ n : Measure (Ω n))) ≤ K)
    (f : BoundedContinuousFunction X ℂ) :
    Tendsto (fun n ↦ ∫ u, (((A n).indicator (fun x ↦ Real.exp (Z n x)) u : ℝ) : ℂ) * f (Y n u)
      ∂(μ n : Measure (Ω n))) atTop
      (𝓝 ((↑(∫ s : ℝ, Real.exp s ∂(G : Measure ℝ)) : ℂ) * ∫ x, f x ∂(Q : Measure X))) := by
  let w n := (A n).indicator (fun x ↦ Real.exp (Z n x))
  let F (n : ℕ) (u : Ω n) := (Y n u,w n u)
  let F' (n : ℕ) (u : Ω n) := (Y n u,Real.exp (Z n u))
  let P := Q.prod (G.map Real.exp)
  have hw (n : ℕ) : Measurable (w n) := (Real.continuous_exp.measurable.comp (hZ n)).indicator (hA n)
  have hF (n : ℕ) : Measurable (F n) := (hY n).prodMk (hw n)
  have hF' (n : ℕ) : Measurable (F' n) := (hY n).prodMk (Real.continuous_exp.measurable.comp (hZ n))
  let T (p : ℝ × X) := (p.2,Real.exp p.1)
  have hT : Continuous T := continuous_snd.prodMk (Real.continuous_exp.comp continuous_fst)
  have hMap : (G.prod Q).map T = P := by
    change (G.prod Q).map (Prod.map id Real.exp ∘ Prod.swap) = _
    rw [← probabilityMeasure_map_comp _ measurable_swap (measurable_id.prodMap Real.continuous_exp.measurable),
      ProbabilityMeasure.prod_swap, ← ProbabilityMeasure.map_prod_map _ _ measurable_id Real.continuous_exp.measurable,
      show Q.map id = Q from ProbabilityMeasure.toMeasure_injective Measure.map_id]
  have hFree : Tendsto (fun n ↦ (μ n).map (F' n)) atTop (𝓝 P) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hLog hT
    rw [hMap] at h
    exact h.congr fun n ↦ probabilityMeasure_map_comp _ ((hZ n).prodMk (hY n)) hT.measurable
  have hClip : Tendsto (fun n ↦ (μ n).map (F n)) atTop (𝓝 P) := by
    apply tendsto_probabilityMeasure_map_of_coupling_tail μ hF' hF hFree
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)
    intro u hu
    by_contra h
    have he : F n u = F' n u := by unfold F F' w; rw [Set.indicator_of_mem (not_not.mp h)]
    change ε < dist (F n u) (F' n u) at hu
    rw [he,dist_self] at hu
    exact hε.not_gt hu
  have hMom : ∀ᶠ n in atTop, Integrable (fun p : X × ℝ ↦ p.2^2)
      ((μ n).map (F n) : Measure (X × ℝ)) ∧
      (∫ p : X × ℝ, p.2^2 ∂((μ n).map (F n) : Measure (X × ℝ))) ≤ K := by
    have hp : Measurable (fun p : X × ℝ ↦ p.2 ^ 2) := measurable_snd.pow_const 2
    filter_upwards [hSq] with n hn
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [integrable_map_measure hp.aestronglyMeasurable (hF n).aemeasurable,
      integral_map (hF n).aemeasurable hp.aestronglyMeasurable]
    exact hn
  have h := (integrable_and_tendsto_crossoverReturnWeightedTest hClip hMom f).2
  have hJ : (∫ p : X × ℝ, (p.2:ℂ)*f p.1 ∂(P : Measure (X × ℝ))) =
      (↑(∫ s : ℝ, Real.exp s ∂(G : Measure ℝ)) : ℂ) * ∫ x, f x ∂(Q : Measure X) := by
    rw [show (P : Measure (X × ℝ)) = (Q : Measure X).prod ((G : Measure ℝ).map Real.exp) from rfl]
    simp_rw [fun p : X × ℝ ↦ mul_comm (p.2 : ℂ) (f p.1)]
    rw [integral_prod_mul, integral_complex_ofReal]
    have hE : (∫ s : ℝ, s ∂(G : Measure ℝ).map Real.exp) =
        ∫ s : ℝ, Real.exp s ∂(G : Measure ℝ) :=
      integral_map Real.continuous_exp.measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hE]
    exact mul_comm _ _
  rw [hJ] at h
  refine h.congr fun n ↦ ?_
  simp only [ProbabilityMeasure.toMeasure_map]
  have hi : AEStronglyMeasurable (fun p : X × ℝ ↦ (p.2:ℂ)*f p.1)
      ((μ n : Measure (Ω n)).map (F n)) :=
    ((Complex.continuous_ofReal.comp continuous_snd).mul (f.continuous.comp continuous_fst)).aestronglyMeasurable
  rw [integral_map (hF n).aemeasurable hi]

end NHBandPoisson
