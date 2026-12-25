module

public import NHBandPoisson.RealWeakSecondMomentCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite-dimensional weak convergence and convergence of the
coordinate second moments give a single mean-square vector coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

set_option maxHeartbeats 2000000 in
theorem exists_euclideanLaw_meanSquareCoupling_of_weak
    (P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I)) (Q : ProbabilityMeasure (EuclideanSpace ℝ I))
    (hWeak : Tendsto P atTop (𝓝 Q))
    (hP : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (P n : Measure (EuclideanSpace ℝ I)))
    (hQ : ∀ i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (Q : Measure (EuclideanSpace ℝ I)))
    (hMoment : ∀ i, Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂(P n : Measure (EuclideanSpace ℝ I)))
      atTop (𝓝 (∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂(Q : Measure (EuclideanSpace ℝ I))))) :
    ∃ C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I),
      (∀ n, (C n).map Prod.fst = P n) ∧ (∀ n, (C n).map Prod.snd = Q) ∧
      Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
        ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0) := by
  let V := EuclideanSpace ℝ I
  have hId (R : ProbabilityMeasure V) : observationLaw (R : Measure V) measurable_id = R :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  obtain ⟨μ, hμQ, hμP, hAE⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ (P n : Measure V)) (Q : Measure V) (fun _ ↦ id) (fun _ ↦ measurable_id) id measurable_id
    (by simpa only [hId] using hWeak)
  let Ω := (V × ℝ) × (ℕ → V)
  let X (n : ℕ) (x : Ω) := x.2 n
  let Y (x : Ω) := x.1.1
  have hX n : Measurable (X n) := (measurable_pi_apply n).comp measurable_snd
  have hY : Measurable Y := measurable_fst.comp measurable_fst
  have hXP n : MeasurePreserving (X n) μ (P n : Measure V) := ⟨hX n, hμP n⟩
  have hYP : MeasurePreserving Y μ (Q : Measure V) := ⟨hY, hμQ⟩
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mp (hμQ.symm ▸ inferInstance)
  let C n := observationLaw μ ((hX n).prodMk hY)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (fun x ↦ (X n x, Y x))).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((hX n).prodMk hY)]
    exact hμP n
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (fun x ↦ (X n x, Y x))).map Prod.snd = _
    rw [Measure.map_map measurable_snd ((hX n).prodMk hY)]
    exact hμQ
  · let e (i : I) (x : V) := x i
    have hE i : Continuous (e i) := PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i
    let D n i (x : Ω) := ((X n x) i - (Y x) i) ^ 2
    have hX₂ n i : MemLp (e i ∘ X n) 2 μ := (hP n i).comp_measurePreserving (hXP n)
    have hY₂ i : MemLp (e i ∘ Y) 2 μ := (hQ i).comp_measurePreserving hYP
    have hD n i : Integrable (D n i) μ :=
      (memLp_two_iff_integrable_sq ((hX₂ n i).sub (hY₂ i)).aestronglyMeasurable).mp
        ((hX₂ n i).sub (hY₂ i))
    have hMom {R : ProbabilityMeasure V} {F : Ω → V} (hF : MeasurePreserving F μ (R : Measure V)) (i : I) :
        (∫ x, (e i (F x)) ^ 2 ∂μ) = ∫ y : V, (e i y) ^ 2 ∂(R : Measure V) := by
      have h := integral_map hF.aemeasurable ((hE i).pow 2).measurable.aestronglyMeasurable
      rw [hF.map_eq] at h
      exact h.symm
    have hL (i : I) : Tendsto (fun n ↦ ∫ x, D n i x ∂μ) atTop (𝓝 0) := by
      apply tendsto_integral_sq_sub_of_ae_and_second_moments μ (hX₂ · i) (hY₂ i)
      · exact hAE.mono fun w hw ↦ (hE i).continuousAt.tendsto.comp hw
      · simpa only [Function.comp_def, hMom (hXP _) i, hMom hYP i] using hMoment i
    have hLsum := tendsto_finsetSum (Finset.univ : Finset I) (fun i _ ↦ hL i)
    simp only [Finset.sum_const_zero] at hLsum
    apply hLsum.congr
    intro n
    have hF : Measurable (fun x : V × V ↦ ‖x.1 - x.2‖ ^ 2) :=
      ((continuous_fst.sub continuous_snd).norm.pow 2).measurable
    change (∑ i, ∫ x, D n i x ∂μ) = ∫ x : V × V, ‖x.1 - x.2‖ ^ 2 ∂μ.map (fun x ↦ (X n x, Y x))
    rw [integral_map ((hX n).prodMk hY).aemeasurable hF.aestronglyMeasurable,
      ← integral_finsetSum _ (fun i _ ↦ hD n i)]
    apply integral_congr_ae
    filter_upwards with x
    exact (EuclideanSpace.real_norm_sq_eq (X n x - Y x)).symm

end NHBandPoisson
