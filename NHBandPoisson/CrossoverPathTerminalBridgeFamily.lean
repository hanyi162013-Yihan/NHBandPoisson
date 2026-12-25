module

public import NHBandPoisson.CrossoverBrownianShearBridge
public import NHBandPoisson.ProbabilityMeasureMapFamily

/-! Terminal bridges depend continuously on the preceding weight paths
and on the pinned endpoint whenever their Gram covariance is nonsingular. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "V" => C(unitInterval,E)
local notation "M" => C(unitInterval,Matrix I I ℝ)

set_option maxHeartbeats 1700000 in
theorem continuous_crossoverGaussianRowDriverPath_joint :
    Continuous (fun p : M×E ↦ crossoverGaussianRowDriverPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e (p : (M×E)×unitInterval) : Matrix I I ℝ := p.1.1 p.2
  have he : Continuous e :=
    (continuous_eval : Continuous (fun q : M×unitInterval ↦ q.1 q.2)).comp
      (continuous_fst.fst.prodMk continuous_snd)
  have hE : Continuous (fun p : (M×E)×unitInterval ↦ p.1.2) := continuous_fst.snd
  have h := (continuous_gaussianMatrixReadout_joint (I:=I) (J:=I)).comp (he.prodMk hE)
  change Continuous (fun p : (M×E)×unitInterval ↦ crossoverGaussianRowDriverPath p.1.1 p.1.2 p.2)
  simp only [crossoverGaussianRowDriverPath_apply]
  exact h

attribute [local irreducible] crossoverGaussianRowDriverPath crossoverMatrixTerminalRegressionPath

set_option maxHeartbeats 2500000 in
theorem continuous_crossoverPathTerminalBridgeLaw_family
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : X→ProbabilityMeasure V) (hP : Continuous P)
    (hC : Continuous (fun x ↦ crossoverMatrixRowEndpointCrossMoment (P x)))
    (hEnd : ∀ x,IsUnit (crossoverMatrixRowEndpointCrossMoment (P x) 1).det) :
    Continuous (fun p : X×E ↦ crossoverPathTerminalBridgeLaw (P p.1) p.2) := by
  let C (x : X) := crossoverMatrixRowEndpointCrossMoment (P x)
  let A (x : X) := crossoverMatrixTerminalCoefficient (C x)
  have hC' : Continuous C := hC
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : ContinuousAt (crossoverMatrixTerminalCoefficient (I:=I)) (C x) :=
      continuousAt_crossoverMatrixTerminalCoefficient (C x) (hEnd x)
    exact hx.tendsto.comp (hC'.tendsto x)
  let R (p : (X×E)×V) := crossoverMatrixTerminalRegressionPath (A p.1.1) p.2
  let U (p : (X×E)×V) := crossoverGaussianRowDriverPath (A p.1.1) p.1.2
  have hArg : Continuous (fun p : (X×E)×V ↦ A p.1.1) := hA.comp continuous_fst.fst
  have hR : Continuous R :=
    continuous_crossoverMatrixTerminalRegressionPath.comp (hArg.prodMk continuous_snd)
  have hEndpoint : Continuous (fun p : (X×E)×V ↦ p.1.2) := continuous_fst.snd
  have hImage : Continuous (fun p : (X×E)×V ↦ (A p.1.1,p.1.2)) := hArg.prodMk hEndpoint
  have hU : Continuous U := by
    change Continuous ((fun z : M×E ↦ crossoverGaussianRowDriverPath z.1 z.2) ∘
      (fun p : (X×E)×V ↦ (A p.1.1,p.1.2)))
    exact (continuous_crossoverGaussianRowDriverPath_joint (I:=I)).comp hImage
  let F (p : (X×E)×V) := R p+U p
  have hF : Continuous F := hR.add hU
  have hMap : Continuous (fun p : (X×E)×ProbabilityMeasure V ↦ p.2.map (fun f ↦ F (p.1,f))) :=
    continuous_probabilityMeasure_map_family hF
  have h := hMap.comp (continuous_id.prodMk (hP.comp continuous_fst))
  refine h.congr fun p ↦ ?_
  have hReg : Measurable (crossoverMatrixTerminalRegressionPath (A p.1)) :=
    (continuous_crossoverMatrixTerminalRegressionPath.comp (continuous_const.prodMk continuous_id)).measurable
  have hAdd : Measurable (fun f : V ↦ f+crossoverGaussianRowDriverPath (A p.1) p.2) :=
    measurable_id.add measurable_const
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,crossoverPathTerminalBridgeLaw]
  change (P p.1:Measure V).map (fun f ↦ F (p,f))=
    ((P p.1:Measure V).map (crossoverMatrixTerminalRegressionPath (A p.1))).map
      (fun f ↦ f+crossoverGaussianRowDriverPath (A p.1) p.2)
  rw [Measure.map_map hAdd hReg]
  rfl

end NHBandPoisson
