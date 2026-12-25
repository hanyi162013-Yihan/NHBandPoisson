module

public import NHBandPoisson.CrossoverChannelIidBrownianGridLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! The free innovation paths converge jointly over the Hermitian channels. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverChannelIidOpenPath {I : Type*} (l : ℕ) (x : Fin (l+1) × I → ℝ) : I → P :=
  fun a ↦ crossoverIidGaussianOpenPathSample l (fun i ↦ x (i,a))

theorem continuous_crossoverChannelIidOpenPath {I : Type*} (l : ℕ) :
    Continuous (crossoverChannelIidOpenPath (I := I) l) :=
  continuous_pi fun a ↦ (continuous_crossoverIidGaussianOpenPathSample l).comp
    (continuous_pi fun i ↦ continuous_apply (i,a))

def crossoverUnitBrownianOpenPathProductLaw (I : Type*) [Fintype I] : ProbabilityMeasure (I → P) :=
  ProbabilityMeasure.pi (fun _ : I ↦ crossoverUnitBrownianOpenPathLaw)

def crossoverOpenPathGridEval {I : Type*} {r : ℕ} (t : Fin (r+1) → unitInterval)
    (f : I → P) : Fin (r+1) → I → ℝ := fun j a ↦ f a (t j)

theorem continuous_crossoverOpenPathGridEval {I : Type*} {r : ℕ} (t : Fin (r+1) → unitInterval) :
    Continuous (crossoverOpenPathGridEval (I := I) t) :=
  continuous_pi fun j ↦ continuous_pi fun a ↦ (continuous_eval_const (t j)).comp (continuous_apply a)

theorem map_crossoverUnitBrownianOpenPathProductLaw_grid
    (I : Type*) [Fintype I] {r : ℕ} (t : Fin (r+1) → unitInterval) :
    (crossoverUnitBrownianOpenPathProductLaw I).map (crossoverOpenPathGridEval t) =
      crossoverUnitBrownianOpenGridProductLaw I t := by
  classical
  let T (f : P) : EuclideanSpace ℝ (Fin (r+1)) := WithLp.toLp 2 (fun i ↦ f (t i))
  let F (v : I → EuclideanSpace ℝ (Fin (r+1))) (i : Fin (r+1)) (a : I) : ℝ := v a i
  have hT : Measurable T := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (continuous_eval_const (t i)).measurable)
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (r+1) ↦ ℝ) i).measurable.comp
      (measurable_pi_apply (a : I))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverUnitBrownianOpenPathProductLaw, crossoverUnitBrownianOpenGridProductLaw,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
  change (Measure.pi (fun _ : I ↦ (crossoverUnitBrownianOpenPathLaw : Measure P))).map
    (F ∘ fun f a ↦ T (f a)) =
      (Measure.pi (fun _ : I ↦ (crossoverUnitBrownianOpenPathLaw : Measure P).map T)).map F
  have hB : Measurable (fun (f : I → P) a ↦ T (f a)) :=
    measurable_pi_iff.mpr fun a ↦ hT.comp (measurable_pi_apply a)
  rw [← Measure.map_map hF hB]
  congr 1
  exact Measure.pi_map_pi (fun _ ↦ hT.aemeasurable)

theorem map_crossoverChannelIidOpenPath_eq_pi (I : Type*) [Fintype I] (l : ℕ) :
    (crossoverChannelGaussianProbability I (l+1)).map (crossoverChannelIidOpenPath l) =
      ProbabilityMeasure.pi (fun _ : I ↦
        (crossoverGaussianBlockProbability (l+1)).map (crossoverIidGaussianOpenPathSample l)) := by
  classical
  let L := l+1
  let μ := (crossoverChannelGaussianProbability I L : Measure (Fin L × I → ℝ))
  let ν := Measure.pi (fun _ : I ↦ crossoverGaussianBlockLaw L)
  let R (x : Fin L × I → ℝ) (a : I) (i : Fin L) := x (i,a)
  let A := crossoverIidGaussianOpenPathSample l
  let T (z : I → Fin L → ℝ) (a : I) := A (z a)
  have hA := (continuous_crossoverIidGaussianOpenPathSample l).measurable
  have hT : Measurable T := measurable_pi_iff.mpr fun a ↦ hA.comp (measurable_pi_apply a)
  have hR : MeasurePreserving R μ ν :=
    (measurePreserving_curry_const (I := I) (J := Fin L) (gaussianReal 0 1)).comp
      (measurePreserving_piCongrLeft (fun _ : I × Fin L ↦ gaussianReal 0 1) (Equiv.prodComm (Fin L) I))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
  change μ.map (T ∘ R) = Measure.pi (fun _ : I ↦ (crossoverGaussianBlockLaw L).map A)
  rw [← Measure.map_map hT hR.measurable, hR.map_eq]
  exact Measure.pi_map_pi (fun _ ↦ hA.aemeasurable)

theorem tendsto_crossoverChannelIidOpenPathLaw (I : Type*) [Fintype I]
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (crossoverChannelGaussianProbability I (l n+1)).map (crossoverChannelIidOpenPath (l n)))
      atTop (𝓝 (crossoverUnitBrownianOpenPathProductLaw I)) := by
  have h := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun _ : I ↦ tendsto_crossoverIidGaussianOpenPathLaw l hl))
  exact h.congr fun n ↦ (map_crossoverChannelIidOpenPath_eq_pi I (l n)).symm

end NHBandPoisson
