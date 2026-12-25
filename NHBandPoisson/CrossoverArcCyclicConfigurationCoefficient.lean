module

public import NHBandPoisson.CrossoverArcAlternatingGapCoefficient
public import NHBandPoisson.CrossoverArcGapOrigin
public import NHBandPoisson.CrossoverArcCircleHeatRegularity

/-! The ordered cyclic configurations with one family restricted to an
arc give the paper's heat-kernel simplex coefficients. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace NHBandPoisson

def crossoverArcCyclicExteriorInsertion (k : ℝ→ℝ) (x a b : ℝ) : ℝ :=
  let v := x+a+b
  (∫ y in (0:ℝ)..x, k (1/2+a+(y-v)))+
    (∫ y in v..1, k (1/2+a+(y-v)))

def crossoverArcCyclicConfigurationCoefficient (k : ℝ→ℝ) (d : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..d, crossoverArcOrderedInteriorIntegral x d (crossoverArcCyclicExteriorInsertion k x)
    (crossoverArcAlternatingGapWord m) 0 0

theorem crossoverArcCyclicConfigurationCoefficient_eq (k : ℝ→ℝ) (hk : Continuous k)
    (hPeriod : Function.Periodic k 1) (hMass : (∫ y in (0:ℝ)..1,k y)=1)
    {d : ℝ} (hd : 0≤d) (m : ℕ) :
    crossoverArcCyclicConfigurationCoefficient k d m=crossoverArcShortArcCoefficient k d m := by
  cases m with
  | zero =>
    simpa only [crossoverArcCyclicConfigurationCoefficient,crossoverArcAlternatingGapWord,
      crossoverArcOrderedInteriorIntegral,crossoverArcCyclicExteriorInsertion,add_zero] using
      (crossoverArcShortArcCoefficient_zero_eq_cyclicIntegral k hk hPeriod hMass d).symm
  | succ m =>
    have hExt (x : ℝ) : crossoverArcCyclicExteriorInsertion k x=crossoverArcHeatSpan k := by
      funext a b
      exact crossoverArc_cyclicExteriorHeatGap_eq k hk hPeriod
        (u:=x) (v:=x+a+b) (a:=a) (b:=b) (by ring)
    unfold crossoverArcCyclicConfigurationCoefficient
    simp_rw [hExt,crossoverArcOrderedInteriorIntegral_eq_gapSteps,add_zero]
    rw [crossoverArc_integral_gapOrigin_eq _ _ (continuous_crossoverArcHeatSpan hk) 0 0 hd]
    exact (crossoverArcShortArcCoefficient_succ_eq_alternatingGaps m k hk hd).symm

theorem crossoverArcCyclicConfigurationCoefficient_circleHeat_eq {t : ℝ≥0} (ht : 0<t)
    {d : ℝ} (hd : 0≤d) (m : ℕ) :
    crossoverArcCyclicConfigurationCoefficient (crossoverArcCircleHeatValue t) d m =
      crossoverArcShortArcCoefficient (crossoverArcCircleHeatValue t) d m :=
  crossoverArcCyclicConfigurationCoefficient_eq _ (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_periodic _) (integral_crossoverArcCircleHeatValue ht) hd m

end NHBandPoisson
