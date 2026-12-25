module

public import NHBandPoisson.CrossoverArcInteriorGapIntegral
public import NHBandPoisson.CrossoverArcCutMarkIntegral

/-! The two actual alternating bridge words give the short-arc
heat coefficient in every degree. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Y[" n "]" => (Fin (2*n+1)→ℝ)

theorem crossoverArc_integral_interiorGap_eq_shortArcCoefficient (n : ℕ) (k : ℝ→ℝ)
    (hk : Continuous k) (hp : Function.Periodic k 1) (hMass : (∫ x in (0:ℝ)..1,k x)=1)
    {d : ℝ} (hd : 0≤d) :
    (∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,
      crossoverArcHeatSpan k (crossoverArcCyclicInteriorGapA n t) (crossoverArcCyclicInteriorGapB n t)) =
      crossoverArcShortArcCoefficient k d n := by
  let B (t : Y[n]) := crossoverArcHeatSpan k (crossoverArcCyclicInteriorGapA n t)
    (crossoverArcCyclicInteriorGapB n t)
  have hB : Continuous B := (continuous_crossoverArcHeatSpan hk).comp
    ((continuous_crossoverArcCyclicInteriorGapA n).prodMk (continuous_crossoverArcCyclicInteriorGapB n))
  have hBI : IntegrableOn B (crossoverArcOrderedTimeSimplex (2*n+1) 0 d) :=
    (hB.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (crossoverArcOrderedTimeSimplex_subset_cube _ _ _)
  have hExt (x : ℝ) : crossoverArcCyclicExteriorInsertion k x=crossoverArcHeatSpan k := by
    funext a b
    exact crossoverArc_cyclicExteriorHeatGap_eq k hk hp
      (u:=x) (v:=x+a+b) (a:=a) (b:=b) (by ring)
  change (∫ t in crossoverArcOrderedTimeSimplex (2*n+1) 0 d,B t)=_
  rw [crossoverArc_integral_orderedTimeSimplex_cons hd B hBI,
    ← crossoverArcCyclicConfigurationCoefficient_eq k hk hp hMass hd n]
  unfold crossoverArcCyclicConfigurationCoefficient
  simp_rw [hExt]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hd] at hx
  have h := crossoverArcOrderedInteriorIntegral_eq_chronological n x d
    (crossoverArcHeatSpan k) (continuous_crossoverArcHeatSpan hk) x 0 0 (by simp) hx.2
  simpa only [B,zero_add] using h.symm

theorem crossoverArc_chronologicalCut_heat_sum_eq_shortArcCoefficient (n : ℕ) (k : ℝ→ℝ)
    (hk : Continuous k) (hp : Function.Periodic k 1) (hMass : (∫ x in (0:ℝ)..1,k x)=1)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) :
    (∫ u in crossoverArcChronologicalCut n false d,k (1/2+crossoverArcOrderedBridgeSpan false u))+
      (∫ u in crossoverArcChronologicalCut n true d,k (1/2+crossoverArcOrderedBridgeSpan true u)) =
      crossoverArcShortArcCoefficient k d n := by
  rw [crossoverArc_chronologicalCut_heat_sum_eq_interior n k hk hp hd₁]
  exact crossoverArc_integral_interiorGap_eq_shortArcCoefficient n k hk hp hMass hd

def crossoverArcBridgeAverageCoefficient (T : ℝ≥0) (d : ℝ) (n : ℕ) (reverse : Bool) : ℂ :=
  let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
  ∑' m : ℤ, ∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
    crossoverArcBridgeAlternatingWord (n+1) m reverse (crossoverArcIntervalMark d) f) ∂μ

theorem crossoverArcBridgeAverageCoefficient_sum_eq_shortArcCoefficient {T : ℝ≥0} (hT : 0<T)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (n : ℕ) :
    crossoverArcBridgeAverageCoefficient T d n false+crossoverArcBridgeAverageCoefficient T d n true =
      (crossoverArcShortArcCoefficient (crossoverArcCircleHeatValue T⁻¹) d n:ℂ) := by
  let k := crossoverArcCircleHeatValue T⁻¹
  have ht : 0<T⁻¹ := inv_pos.mpr hT
  have hEq (reverse : Bool) :
      crossoverArcBridgeAverageCoefficient T d n reverse =
        ((∫ u in crossoverArcChronologicalCut n reverse d,k (1/2+crossoverArcOrderedBridgeSpan reverse u)):ℝ) := by
    unfold crossoverArcBridgeAverageCoefficient
    rw [crossoverArcBridgeAlternatingCoefficient_eq_heat (n+1) hT reverse _
      (measurable_crossoverArcIntervalMark d) (fun x _ ↦ norm_crossoverArcIntervalMark_le_one d x)]
    rw [crossoverArc_integral_intervalMark_eq_cut n reverse d]
    exact integral_complex_ofReal
  rw [hEq false,hEq true,← Complex.ofReal_add]
  exact congrArg Complex.ofReal (crossoverArc_chronologicalCut_heat_sum_eq_shortArcCoefficient n k
    (continuous_crossoverArcCircleHeatValue ht) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd hd₁)

end NHBandPoisson
