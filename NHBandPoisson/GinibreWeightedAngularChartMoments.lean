module

public import NHBandPoisson.GinibreWeightedAngularChart
public import NHBandPoisson.GinibreScalarReferenceMarginals

/-! The original angular height and winding estimate after absolute
cutoff reweighting and adjoining the two other reference fields. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
local notation "G" => ComplexUnitary (Fin k)
local notation "J" => Fin (l+1)
local notation "Samples" => (J → G)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 2800000 in
theorem lintegral_ginibreWeightedAngularChart_height_and_winding
    (μ : Measure X) (ν : Measure Y) (ω : Measure Samples) [SFinite ν] [SFinite ω]
    (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    {ε : ℝ} (hε : 0<ε) (u : Samples → ℝ) (hu : Measurable u)
    (γ : Samples → J → G) (hγ : Measurable γ) (ξ : Samples → J → M) (hξ : Measurable ξ)
    (c : ℝ) (p : ℕ) (hp : 0<p) {t A D : ℝ} (ht : 0≤t) (hA : 0≤A) (hD : 0≤D) :
    let S : Set Samples := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff ε) u
    let m := μ.prod (ν.prod (ω.withDensity w))
    let s (x : Samples) := ginibreHeatPrefixMaximum (γ x)
    let d (x : Samples) := ∑ i, (ξ x i).trace.re
    let θ (x : X×Y×Samples) := c*d x.2.2
    ∀ {B : ℝ≥0∞}, B≠⊤ → (∫⁻ x, (w x)^2 ∂ω)≤B →
      eLpNorm s ((2*p:ℕ):ℝ≥0∞) (ω.restrict S)≤ENNReal.ofReal (A*Real.sqrt t) →
      ω.restrict S {x | d x≠0}≤ENNReal.ofReal (D*t^p) →
      (∫⁻ x : X×Y×Samples, ENNReal.ofReal ((s x.2.2)^p) ∂m)≤B^(1/2:ℝ)*ENNReal.ofReal ((A*Real.sqrt t)^p) ∧
      m {x | θ x≠0}≤B^(1/2:ℝ)*ENNReal.ofReal (Real.sqrt D*(Real.sqrt t)^p) := by
  intro S w m s d θ B hB hw₂ hHeight hWind
  let ω₀ := ω.restrict S
  let η := μ.prod (ν.prod (ω₀.withDensity w))
  have he : m=η := by
    unfold m η ω₀
    rw [ginibreAngularAbsoluteLikelihood_withDensity_eq_restrict ω hε u]
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff ε).measurable hu
  have hω₀ : ω₀ Set.univ≤1 := (Measure.restrict_le_self (s:=S) (μ:=ω) _).trans hω
  have hw₂' : (∫⁻ x, (w x)^2 ∂ω₀)≤B := (setLIntegral_le_lintegral _ _).trans hw₂
  have hs : Measurable s := (measurable_ginibreHeatPrefixMaximum k (l+1)).comp hγ
  have hd : Measurable d := Finset.measurable_fun_sum _ fun i _ ↦ Complex.measurable_re.comp
    (continuous_id.matrix_trace.measurable.comp ((measurable_pi_apply i).comp hξ))
  have hT : MeasurableSet {x | d x≠0} := (measurableSet_eq_fun hd measurable_const).compl
  have hPow := lintegral_pow_nonneg_le_of_eLpNorm_ginibre ω₀ s hs
    (fun x ↦ ginibreHeatPrefixMaximum_nonneg (γ x)) (show 0<2*p by omega)
    (mul_nonneg hA (Real.sqrt_nonneg _)) hHeight
  rw [he]
  constructor
  · refine (lintegral_last_ginibreScalarReference_le μ ν ω₀ hμ hν hω₀ w hw hB hw₂'
      (fun x ↦ ENNReal.ofReal ((s x)^p)) (hs.pow_const _).ennreal_ofReal).trans ?_
    have hSq (x : Samples) : ENNReal.ofReal ((s x)^p)^2=ENNReal.ofReal ((s x)^(2*p)) := by
      rw [← ENNReal.ofReal_pow (pow_nonneg (ginibreHeatPrefixMaximum_nonneg _) _),← pow_mul,Nat.mul_comm p 2]
    simp only [hSq]
    refine mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hPow (by norm_num)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
      Nat.mul_comm 2 p,pow_mul,Real.sqrt_sq (by positivity)]
  · have hSub : {x | θ x≠0}⊆{x : X×Y×Samples | x.2.2∈{y | d y≠0}} := by
      intro x hx hd₀
      exact hx (by unfold θ; rw [hd₀,mul_zero])
    refine (measure_mono hSub).trans ((ginibreScalarReference_angular_event_le μ ν ω₀ hμ hν hω₀ w hw hB hw₂' hT).trans ?_)
    apply mul_le_mul' le_rfl
    refine (ENNReal.rpow_le_rpow hWind (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
      Real.sqrt_mul hD]
    rw [Real.sqrt_eq_rpow (t^p),← Real.rpow_natCast_mul ht,mul_comm (p:ℝ) (1/2),
      Real.rpow_mul_natCast ht,Real.sqrt_eq_rpow t]

end NHBandPoisson
