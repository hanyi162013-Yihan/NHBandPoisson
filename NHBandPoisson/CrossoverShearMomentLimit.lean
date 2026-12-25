module

public import NHBandPoisson.CrossoverJointShearConditioning
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Fourth moments of the free shear pass to the limit and control
the covariance that enters the terminal projection. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

theorem integrable_norm_fourth_of_weak_uniform_bound
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ→ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 μ₀))
    {B : ℝ} (hB : ∀ᶠ n in atTop,Integrable (fun x : E ↦ ‖x‖^4) (μ n:Measure E) ∧
      (∫ x : E,‖x‖^4 ∂(μ n:Measure E))≤B) :
    Integrable (fun x : E ↦ ‖x‖^4) (μ₀:Measure E) ∧ (∫ x : E,‖x‖^4 ∂(μ₀:Measure E))≤B := by
  let f (x : E) := ‖x‖^4
  have h₀ (x : E) : 0≤f x := by unfold f; positivity
  have hf : Continuous f := continuous_norm.pow 4
  have hUpper : ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (f x) ∂(μ n:Measure E))≤ENNReal.ofReal B := by
    filter_upwards [hB] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (ae_of_all _ h₀)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hBound : (∫⁻ x,ENNReal.ofReal (f x) ∂(μ₀:Measure E))≤ENNReal.ofReal B := by
    apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf h₀
      (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG)).trans
    apply Filter.liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨n,hb',hCap⟩ := (hb.and hUpper).exists
    exact hb'.trans hCap
  have hfI : Integrable f (μ₀:Measure E) := by
    refine ⟨hf.measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (h₀ _)]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  have hB₀ : 0≤B := by
    obtain ⟨n,hn⟩ := hB.exists
    exact (integral_nonneg h₀).trans hn.2
  refine ⟨hfI,(ENNReal.ofReal_le_ofReal_iff hB₀).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ h₀)]
  exact hBound

set_option maxHeartbeats 4200000 in
theorem tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth
    {I : Type} [Fintype I] [DecidableEq I]
    {μ : ℕ→ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ I)}
    {μ₀ : ProbabilityMeasure C(unitInterval,EuclideanSpace ℝ I)}
    (h : Tendsto μ atTop (𝓝 μ₀)) {B : ℝ}
    (hB : ∀ᶠ n in atTop,Integrable (fun x : C(unitInterval,EuclideanSpace ℝ I) ↦ ‖x‖^4) (μ n:Measure _) ∧
      (∫ x : C(unitInterval,EuclideanSpace ℝ I),‖x‖^4 ∂(μ n:Measure _))≤B) :
    Tendsto (fun n ↦ crossoverMatrixRowEndpointCrossMoment (μ n)) atTop
      (𝓝 (crossoverMatrixRowEndpointCrossMoment μ₀)) := by
  let V := C(unitInterval,EuclideanSpace ℝ I)
  have h₂ (P : ProbabilityMeasure V) (h₄ : Integrable (fun x : V ↦ ‖x‖^4) (P:Measure V)) :
      Integrable (fun x : V ↦ ‖x‖^2) (P:Measure V) := by
    refine ((integrable_const (1:ℝ)).add h₄).mono'
      (continuous_norm.pow 2).measurable.aestronglyMeasurable ?_
    apply ae_of_all
    intro x
    change ‖‖x‖^2‖≤1+‖x‖^4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (‖x‖^2-1),sq_nonneg ‖x‖]
  exact tendsto_crossoverMatrixRowEndpointCrossMoment_of_fourth_bound h
    (h₂ μ₀ (integrable_norm_fourth_of_weak_uniform_bound h hB).1)
    (hB.mono fun n hn ↦ h₂ (μ n) hn.1) hB

set_option maxHeartbeats 5300000 in
theorem measurable_crossoverShearConditionalCovariance
    {I : Type} [Fintype I] [DecidableEq I]
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z)
    (T : Ω×Z→C(unitInterval,EuclideanSpace ℝ I)) (hT : Measurable T) :
    Measurable (fun x ↦ crossoverMatrixRowEndpointCrossMoment (μ.map (fun z ↦ T (x,z)))) := by
  let V := C(unitInterval,EuclideanSpace ℝ I)
  let H := C(unitInterval,ℝ)
  let C (x : Ω) (i j : I) : H := ∫ z,crossoverRowEndpointProduct i j (T (x,z)) ∂(μ:Measure Z)
  have hC : Measurable C := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hS : StronglyMeasurable (fun p : Ω×Z ↦ crossoverRowEndpointProduct i j (T p)) :=
      ((continuous_crossoverRowEndpointProduct i j).measurable.comp hT).stronglyMeasurable
    exact (hS.integral_prod_right' (ν:=(μ:Measure Z))).measurable
  have hEq (x : Ω) :
      crossoverMatrixRowEndpointCrossMoment (μ.map (fun z ↦ T (x,z)))=crossoverMatrixPathOfEntries (C x) := by
    unfold crossoverMatrixRowEndpointCrossMoment
    congr 1
    funext i j
    have hRead : Measurable (fun z ↦ T (x,z)) := hT.comp (measurable_const.prodMk measurable_id)
    rw [ProbabilityMeasure.toMeasure_map,integral_map hRead.aemeasurable
      (continuous_crossoverRowEndpointProduct i j).measurable.aestronglyMeasurable]
  simp_rw [hEq]
  exact continuous_crossoverMatrixPathOfEntries.measurable.comp hC

set_option maxHeartbeats 7200000 in
theorem tendsto_crossoverJointShearConditioning_of_fiber_laws
    {X I : Type} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype I] [DecidableEq I]
    {Z : ℕ→Type} [∀ n,MeasurableSpace (Z n)] {Z₀ : Type} [MeasurableSpace Z₀]
    (ν : (n : ℕ)→ProbabilityMeasure (Z n)) (ν₀ : ProbabilityMeasure Z₀)
    (T : (n : ℕ)→X×Z n→C(unitInterval,EuclideanSpace ℝ I))
    (T₀ : X×Z₀→C(unitInterval,EuclideanSpace ℝ I))
    (hT : ∀ n,Measurable (T n)) (hT₀ : Measurable T₀)
    (μ : ℕ→ProbabilityMeasure X) (μ₀ : ProbabilityMeasure X)
    (D : ℕ→Matrix I I ℝ) {D₀ : Matrix I I ℝ} (hD : Tendsto D atTop (𝓝 D₀)) :
    let V := C(unitInterval,EuclideanSpace ℝ I)
    let P (n : ℕ) (x : X) := (ν n).map (fun z ↦ T n (x,z))
    let P₀ (x : X) := ν₀.map (fun z ↦ T₀ (x,z))
    Tendsto (fun n ↦ ((μ n).prod (ν n)).map (fun x ↦ (x.1,T n x))) atTop
      (𝓝 ((μ₀.prod ν₀).map (fun x ↦ (x.1,T₀ x)))) →
    Continuous P₀ →
    (∀ ψ : ℕ→ℕ,Tendsto ψ atTop atTop →
      ∀ {x : ℕ→X} {x₀ : X},Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n ↦ P (ψ n) (x n)) atTop (𝓝 (P₀ x₀))) →
    (∀ K : Set X,IsCompact K → ∃ B : ℝ,
      (∀ᶠ n in atTop,∀ x∈K,
        Integrable (fun y : V ↦ ‖y‖^4) (P n x:Measure V) ∧
        (∫ y : V,‖y‖^4 ∂(P n x:Measure V))≤B)) →
    (∀ K : Set X,IsCompact K → ∃ B : ℝ,∀ x∈K,
      Integrable (fun y : V ↦ ‖y‖^4) (P₀ x:Measure V) ∧
      (∫ y : V,‖y‖^4 ∂(P₀ x:Measure V))≤B) →
    let C (n : ℕ) (x : X) := crossoverMatrixRowEndpointCrossMoment (P n x)
    let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
    (∀ x,IsUnit ((C₀ x) 1).det) →
    let R (A : Matrix I I ℝ) (B : C(unitInterval,Matrix I I ℝ)) (f : V) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient B) f,
        crossoverGaussianReturnDensityRatio A (B 1))
    Tendsto (fun n ↦ ((μ n).prod (ν n)).map (fun x ↦ (x.1,R (D n) (C n x.1) (T n x)))) atTop
      (𝓝 ((μ₀.prod ν₀).map (fun x ↦ (x.1,R D₀ (C₀ x.1) (T₀ x))))) := by
  intro V P P₀ hJoint hP₀ hFiber hFour hFour₀ C C₀ hEnd R
  have hC (n : ℕ) : Measurable (C n) := measurable_crossoverShearConditionalCovariance (ν n) (T n) (hT n)
  have hC₀ : Continuous C₀ := by
    apply continuous_iff_seqContinuous.mpr
    intro x x₀ hx
    have hK := hx.isCompact_insert_range
    obtain ⟨B,hB⟩ := hFour₀ _ hK
    exact tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth
      ((hP₀.tendsto x₀).comp hx) (Eventually.of_forall fun n ↦ hB _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have hSeq (ψ : ℕ→ℕ) (hψ : Tendsto ψ atTop atTop)
      {x : ℕ→X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) :
      Tendsto (fun n ↦ C (ψ n) (x n)) atTop (𝓝 (C₀ x₀)) := by
    obtain ⟨B,hB⟩ := hFour _ hx.isCompact_insert_range
    exact tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth (hFiber ψ hψ hx)
      ((hψ.eventually hB).mono fun n hn ↦ hn _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have h := tendsto_crossoverJointShearConditioning _ hJoint C C₀ hC hC₀ hSeq hEnd D hD
  have hLeft (n : ℕ) : Measurable (fun x : X×Z n ↦ (x.1,T n x)) := measurable_fst.prodMk (hT n)
  have hRight : Measurable (fun x : X×Z₀ ↦ (x.1,T₀ x)) := measurable_fst.prodMk hT₀
  have hR (A : Matrix I I ℝ) : Measurable (fun x : C(unitInterval,Matrix I I ℝ)×V ↦ R A x.1 x.2) := by
    have hRatio : Measurable (fun x : C(unitInterval,Matrix I I ℝ)×V ↦
        crossoverGaussianReturnDensityRatio A (x.1 1)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.div
        ((continuous_eval_const (1:unitInterval)).matrix_det.measurable.comp measurable_fst))
    exact (continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp measurable_fst).prodMk measurable_snd)).prodMk hRatio
  have hRead (A : Matrix I I ℝ) (B : X→C(unitInterval,Matrix I I ℝ)) (hB : Measurable B) :
      Measurable (fun x : X×V ↦ (x.1,R A (B x.1) x.2)) :=
    measurable_fst.prodMk ((hR A).comp ((hB.comp measurable_fst).prodMk measurable_snd))
  have hEq : (((μ₀.prod ν₀).map (fun x ↦ (x.1,T₀ x))).map (fun x ↦ (x.1,R D₀ (C₀ x.1) x.2)))=
      (μ₀.prod ν₀).map (fun x ↦ (x.1,R D₀ (C₀ x.1) (T₀ x))) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (hRead D₀ C₀ hC₀.measurable) hRight
  dsimp only at h
  rw [hEq] at h
  apply h.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (hRead (D n) (C n) (hC n)) (hLeft n)

end NHBandPoisson
