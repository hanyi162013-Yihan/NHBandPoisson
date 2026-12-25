module

public import NHBandPoisson.CrossoverJointShearConditioning

/-! Terminal regression and the return-density ratio preserve an
independent mark carried by the free weighted-prefix law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 6700000 in
theorem tendsto_crossoverMarkedShearConditioning
    {M X I : Type} [MetricSpace M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [Fintype I] [DecidableEq I]
    {P : ℕ → ProbabilityMeasure (M × (X × C(unitInterval,EuclideanSpace ℝ I)))}
    {G : ProbabilityMeasure M} {Q : ProbabilityMeasure (X × C(unitInterval,EuclideanSpace ℝ I))}
    (hP : Tendsto P atTop (𝓝 (G.prod Q)))
    (C : ℕ → X → C(unitInterval,Matrix I I ℝ)) (C₀ : X → C(unitInterval,Matrix I I ℝ))
    (hC : ∀ n, Measurable (C n)) (hC₀ : Continuous C₀)
    (hSeq : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ {x : ℕ → X} {x₀ : X},
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ C (ψ n) (x n)) atTop (𝓝 (C₀ x₀)))
    (hInv : ∀ x, IsUnit ((C₀ x) 1).det)
    (D : ℕ → Matrix I I ℝ) {D₀ : Matrix I I ℝ} (hD : Tendsto D atTop (𝓝 D₀)) :
    let R (A : Matrix I I ℝ) (B : C(unitInterval,Matrix I I ℝ)) (f : C(unitInterval,EuclideanSpace ℝ I)) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient B) f,
        crossoverGaussianReturnDensityRatio A (B 1))
    let F n (p : X × C(unitInterval,EuclideanSpace ℝ I)) := (p.1, R (D n) (C n p.1) p.2)
    let F₀ (p : X × C(unitInterval,EuclideanSpace ℝ I)) := (p.1, R D₀ (C₀ p.1) p.2)
    Tendsto (fun n ↦ (P n).map (Prod.map id (F n))) atTop (𝓝 (G.prod (Q.map F₀))) := by
  intro R F F₀
  let V := C(unitInterval,EuclideanSpace ℝ I)
  let S := V × ℝ
  let A (x : M × (X × V)) := ((x.1,x.2.1),x.2.2)
  let B (x : (M × X) × S) := (x.1.1,(x.1.2,x.2))
  have hA : Continuous A := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hB : Continuous B := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hI : Tendsto (fun n ↦ (P n).map A) atTop (𝓝 ((G.prod Q).map A)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hA
  have h := tendsto_crossoverJointShearConditioning _ hI (fun n ↦ C n ∘ Prod.snd) (C₀ ∘ Prod.snd)
    (fun n ↦ (hC n).comp measurable_snd) (hC₀.comp continuous_snd)
    (fun ψ hψ _ _ hx ↦ hSeq ψ hψ (continuous_snd.continuousAt.tendsto.comp hx))
    (fun x ↦ hInv x.2) D hD
  have hT (d : Matrix I I ℝ) (c : X → C(unitInterval,Matrix I I ℝ)) (hc : Measurable c) :
      Measurable (fun p : X × V ↦ (p.1, R d (c p.1) p.2)) := by
    have hRatio : Measurable (fun p : X × V ↦ crossoverGaussianReturnDensityRatio d (c p.1 1)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.div
        ((continuous_eval_const (1:unitInterval)).matrix_det.measurable.comp (hc.comp measurable_fst)))
    exact measurable_fst.prodMk ((continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp (hc.comp measurable_fst)).prodMk
        measurable_snd)).prodMk hRatio)
  have hMap (U : ProbabilityMeasure (M × (X × V))) (d : Matrix I I ℝ)
      (c : X → C(unitInterval,Matrix I I ℝ)) (hc : Measurable c) :
      ((U.map A).map (fun p : (M × X) × V ↦ (p.1,R d (c p.1.2) p.2))).map B =
        U.map (Prod.map id (fun p : X × V ↦ (p.1,R d (c p.1) p.2))) := by
    let T (p : (M × X) × V) := (p.1,R d (c p.1.2) p.2)
    have hT' : Measurable T := measurable_fst.prodMk
      (measurable_snd.comp ((hT d c hc).comp (measurable_fst.snd.prodMk measurable_snd)))
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hB.measurable hT', Measure.map_map (hB.measurable.comp hT') hA.measurable]
    rfl
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hB
  change Tendsto _ atTop (𝓝 ((((G.prod Q).map A).map
    (fun p : (M × X) × V ↦ (p.1,R D₀ (C₀ p.1.2) p.2))).map B)) at he
  rw [hMap (G.prod Q) D₀ C₀ hC₀.measurable,
    ← ProbabilityMeasure.map_prod_map _ _ measurable_id (hT D₀ C₀ hC₀.measurable),
    show G.map id = G from ProbabilityMeasure.toMeasure_injective Measure.map_id] at he
  refine he.congr fun n ↦ ?_
  exact hMap (P n) (D n) (C n) (hC n)

end NHBandPoisson
