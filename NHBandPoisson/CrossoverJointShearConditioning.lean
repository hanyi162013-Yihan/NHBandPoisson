module

public import NHBandPoisson.CrossoverShearReturnDensity

/-! Joint weak convergence survives terminal projection and adjoining
the return-density factor when the fiber covariance paths converge. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "V" => C(unitInterval,EuclideanSpace ℝ I)
local notation "K" => Matrix I I ℝ
local notation "P" => C(unitInterval,K)

theorem measurable_crossoverMatrixTerminalCoefficient :
    Measurable (crossoverMatrixTerminalCoefficient (I:=I)) := by
  let B (p : P×K) : P := ⟨fun t ↦ p.1 t*p.2,p.1.continuous.matrix_mul continuous_const⟩
  have hB : Continuous B := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (P×K)×unitInterval ↦ p.1.1 p.2*p.1.2)
    exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).matrix_mul continuous_fst.snd
  have hm : Measurable (fun A : P ↦ (A 1)⁻¹) := by
    have hA : Continuous (fun A : P ↦ A 1) := continuous_eval_const _
    have hDet : Measurable (fun A : P ↦ (A 1).det⁻¹) := hA.matrix_det.measurable.inv
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact hDet.smul hA.matrix_adjugate.measurable
  let _ : OpensMeasurableSpace K := inferInstanceAs (OpensMeasurableSpace (I→I→ℝ))
  let _ : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (I→I→ℝ))
  let _ : SecondCountableTopology P := inferInstanceAs
    (SecondCountableTopology C(unitInterval,I→I→ℝ))
  exact hB.measurable.comp (measurable_id.prodMk hm)

set_option maxHeartbeats 7100000 in
theorem tendsto_crossoverJointShearConditioning
    {X : Type} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (μ : ℕ→ProbabilityMeasure (X×V)) {μ₀ : ProbabilityMeasure (X×V)} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (C : ℕ→X→P) (C₀ : X→P) (hC : ∀ n,Measurable (C n)) (hC₀ : Continuous C₀)
    (hSeq : ∀ ψ : ℕ→ℕ,Tendsto ψ atTop atTop →
      ∀ {x : ℕ→X} {x₀ : X},Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n ↦ C (ψ n) (x n)) atTop (𝓝 (C₀ x₀)))
    (hInv : ∀ x,IsUnit ((C₀ x) 1).det)
    (D : ℕ→K) {D₀ : K} (hD : Tendsto D atTop (𝓝 D₀)) :
    let R (A : K) (B : P) (f : V) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient B) f,
        crossoverGaussianReturnDensityRatio A (B 1))
    Tendsto (fun n ↦ (μ n).map (fun x ↦ (x.1,R (D n) (C n x.1) x.2))) atTop
      (𝓝 (μ₀.map (fun x ↦ (x.1,R D₀ (C₀ x.1) x.2)))) := by
  intro R
  let Fn (n : ℕ) (x : X×V) := (x.1,R (D n) (C n x.1) x.2)
  let F₀ (x : X×V) := (x.1,R D₀ (C₀ x.1) x.2)
  have hRatio (A : K) : Measurable (fun B : P ↦ crossoverGaussianReturnDensityRatio A (B 1)) := by
    exact Real.continuous_sqrt.measurable.comp (measurable_const.div
      ((continuous_eval_const (1:unitInterval)).matrix_det.measurable))
  have hFn (n : ℕ) : Measurable (Fn n) :=
    measurable_fst.prodMk
      ((continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
        ((measurable_crossoverMatrixTerminalCoefficient.comp ((hC n).comp measurable_fst)).prodMk
          measurable_snd)).prodMk ((hRatio (D n)).comp ((hC n).comp measurable_fst)))
  have hMap {ι : Type} {L : Filter ι} {A : ι→K} {B : ι→P} {p : ι→V}
      {A₀ : K} {B₀ : P} {p₀ : V} (hA : Tendsto A L (𝓝 A₀)) (hB : Tendsto B L (𝓝 B₀))
      (hp : Tendsto p L (𝓝 p₀)) (hB₀ : IsUnit (B₀ 1).det) :
      Tendsto (fun n ↦ R (A n) (B n) (p n)) L (𝓝 (R A₀ B₀ p₀)) := by
    have hT := (continuousAt_crossoverMatrixTerminalCoefficient _ hB₀).tendsto.comp hB
    have hP := continuous_crossoverMatrixTerminalRegressionPath.continuousAt.tendsto.comp (hT.prodMk_nhds hp)
    have hE := (continuous_eval_const (1:unitInterval)).continuousAt.tendsto.comp hB
    exact hP.prodMk_nhds (tendsto_crossoverGaussianReturnDensityRatio hA hE hB₀.ne_zero)
  have hF₀ : Continuous F₀ := continuous_iff_continuousAt.mpr fun x ↦
    continuous_fst.continuousAt.prodMk (hMap tendsto_const_nhds
      (hC₀.comp continuous_fst).continuousAt continuous_snd.continuousAt (hInv x.1))
  apply tendsto_probabilityMeasure_map_of_varying_readout hμ Fn hFn F₀ hF₀
  intro ψ hψ x x₀ hx
  have hx₁ := continuous_fst.continuousAt.tendsto.comp hx
  have hx₂ := continuous_snd.continuousAt.tendsto.comp hx
  exact hx₁.prodMk_nhds (hMap (hD.comp hψ) (hSeq ψ hψ hx₁) hx₂ (hInv x₀.1))

end NHBandPoisson
