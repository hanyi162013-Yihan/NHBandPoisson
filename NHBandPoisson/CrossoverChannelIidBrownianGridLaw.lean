module

public import NHBandPoisson.CrossoverIidGaussianOpenPathLaw
public import NHBandPoisson.CrossoverWickChannelOpenGridProduct
public import NHBandPoisson.CrossoverIndependentIntervalLimit

/-! The grid marginal is the explicit product of independent
unit-time Brownian open path evaluations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverUnitBrownianOpenGridLaw {r : ℕ} (t : Fin (r+1) → unitInterval) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin (r+1))) :=
  crossoverUnitBrownianOpenPathLaw.map (fun f ↦ toLp 2 (fun i ↦ f (t i)))

def crossoverUnitBrownianOpenGridProductLaw (I : Type*) [Fintype I] {r : ℕ}
    (t : Fin (r+1) → unitInterval) : ProbabilityMeasure (Fin (r+1) → I → ℝ) :=
  let P : ProbabilityMeasure (I → EuclideanSpace ℝ (Fin (r+1))) :=
    ⟨Measure.pi (fun _ : I ↦ (crossoverUnitBrownianOpenGridLaw t : Measure _)), inferInstance⟩
  ProbabilityMeasure.map P (fun z j a ↦ z a j)

theorem measurePreserving_crossoverFiniteChannelInnovation_family (I : Type*) [Fintype I] (L : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ ↦ fun (a : I) (j : Fin L) ↦ crossoverFiniteChannelInnovations I L x (j,a))
      crossoverInfiniteInnovationLaw (Measure.pi (fun _ : I ↦ crossoverGaussianBlockLaw L)) := by
  have hG := (measurePreserving_curry_const (I := I) (J := Fin L) (gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : I × Fin L ↦ gaussianReal 0 1) (Equiv.prodComm (Fin L) I))
  exact hG.comp (measurePreserving_crossoverFiniteChannelInnovations I L)

set_option maxHeartbeats 9000000 in
theorem tendsto_crossoverChannelIidOpenGridLaw (I : Type*) [Fintype I] {r : ℕ}
    (t : Fin (r+1) → unitInterval) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (crossoverChannelGaussianProbability I (l n+1)).map (crossoverChannelIidOpenGrid (l n) t))
      atTop (𝓝 (crossoverUnitBrownianOpenGridProductLaw I t)) := by
  classical
  let L n := l n+1
  let E := EuclideanSpace ℝ (Fin (r+1))
  let G (f : C(unitInterval,ℝ)) : E := toLp 2 (fun i ↦ f (t i))
  let ν := (crossoverUnitBrownianOpenGridLaw t : Measure E)
  let R (n : ℕ) (x : ℕ → ℝ) (a : I) (j : Fin (L n)) := crossoverFiniteChannelInnovations I (L n) x (j,a)
  let A (n : ℕ) := G ∘ crossoverIidGaussianOpenPathSample (l n)
  let X (n : ℕ) (a : I) (x : ℕ → ℝ) := A n (R n x a)
  have hG : Continuous G := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_eval_const (t i))
  have hA (n : ℕ) : Measurable (A n) := hG.measurable.comp (continuous_crossoverIidGaussianOpenPathSample (l n)).measurable
  have hR (n : ℕ) : MeasurePreserving (R n) crossoverInfiniteInnovationLaw
      (Measure.pi (fun _ : I ↦ crossoverGaussianBlockLaw (L n))) :=
    measurePreserving_crossoverFiniteChannelInnovation_family I (L n)
  have hEval (n : ℕ) (a : I) :
      MeasurePreserving (fun x ↦ R n x a) crossoverInfiniteInnovationLaw (crossoverGaussianBlockLaw (L n)) :=
    (measurePreserving_eval (fun _ : I ↦ crossoverGaussianBlockLaw (L n)) a).comp (hR n)
  have hX (n : ℕ) (a : I) : Measurable (X n a) := (hA n).comp (hEval n a).measurable
  have hInd (n : ℕ) : iIndepFun (X n) crossoverInfiniteInnovationLaw := by
    have hI : iIndepFun (fun a x ↦ R n x a) crossoverInfiniteInnovationLaw := by
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun a ↦ (hEval n a).aemeasurable)).mpr
      rw [(hR n).map_eq]
      congr 1
      funext a
      exact (hEval n a).map_eq.symm
    exact hI.comp (fun _ ↦ A n) (fun _ ↦ hA n)
  have hLim (a : I) : TendstoInDistribution (fun n ↦ X n a) atTop (id : E → E)
      (fun _ ↦ crossoverInfiniteInnovationLaw) ν := by
    refine ⟨fun n ↦ (hX n a).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_crossoverIidGaussianOpenPathLaw l hl) hG
    simp only [Measure.map_id]
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, crossoverGaussianBlockProbability, ProbabilityMeasure.coe_mk]
    change ((crossoverGaussianBlockLaw (L n)).map (crossoverIidGaussianOpenPathSample (l n))).map G =
      crossoverInfiniteInnovationLaw.map (X n a)
    rw [Measure.map_map hG.measurable (continuous_crossoverIidGaussianOpenPathSample (l n)).measurable]
    change (crossoverGaussianBlockLaw (L n)).map (A n) = crossoverInfiniteInnovationLaw.map (A n ∘ fun x ↦ R n x a)
    rw [← Measure.map_map (hA n) (hEval n a).measurable, (hEval n a).map_eq]
  have hJoint := tendstoInDistribution_crossoverIndependentFamily crossoverInfiniteInnovationLaw
    (fun _ : I ↦ ν) X hX hInd hLim
  let T (z : PiLp 2 (fun _ : I ↦ E)) (j : Fin (r+1)) (a : I) := z a j
  have hT : Continuous T := continuous_pi fun j ↦ continuous_pi fun a ↦
    (PiLp.continuous_apply 2 _ j).comp (PiLp.continuous_apply 2 _ a)
  have h := (hJoint.continuous_comp hT).tendsto
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverChannelGaussianProbability, ProbabilityMeasure.coe_mk]
  let Z := crossoverChannelIidOpenGrid (I := I) (l n) t
  have hZ : Measurable Z := measurable_crossoverChannelIidOpenGrid _ _
  have hF := measurePreserving_crossoverFiniteChannelInnovations I (L n)
  change crossoverInfiniteInnovationLaw.map (Z ∘ crossoverFiniteChannelInnovations I (L n)) =
    (Measure.pi (fun _ : Fin (L n) × I ↦ gaussianReal 0 1)).map Z
  rw [← Measure.map_map hZ hF.measurable, hF.map_eq]

end NHBandPoisson
