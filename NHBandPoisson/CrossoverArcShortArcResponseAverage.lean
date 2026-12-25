module

public import NHBandPoisson.CrossoverArcBridgeResponseExchange
public import NHBandPoisson.CrossoverArcShortArcBridgeCoefficient
public import NHBandPoisson.CrossoverArcZeroResponse

/-! The continuum causal response has the paper's short-arc series
after the bridge expectation and signed winding average. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverArcBridgeResponse_average_eq_shortArcSeries {T : ℝ≥0} (hT : 0<T)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (r s : ℂ) (hrs : r*s≠0 ∨ (r=0 ∧ s=0)) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    (∑' m : ℤ,∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcBridgeResponse r s d m f) ∂μ) =
      ∑' n : ℕ,(r*s)^n*(crossoverArcShortArcCoefficient (crossoverArcCircleHeatValue T⁻¹) d n:ℂ) := by
  intro μ
  let F := crossoverArcWeightedBridgePair T d (r*s)
  let W (n : ℕ) (m : ℤ) (reverse : Bool) := crossoverArcWeightedBridgeWord T d n m reverse
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hWind (m : ℤ) (f : P×P) :
      (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
        crossoverArcBridgeResponse r s d m f)=∑' n : ℕ,F n m f := by
    have hPath :
        crossoverArcBridgeResponse r s d m f=∑' n : ℕ,(r*s)^n*
          (crossoverArcBridgeAlternatingWord (n+1) m false (crossoverArcIntervalMark d) f+
            crossoverArcBridgeAlternatingWord (n+1) m true (crossoverArcIntervalMark d) f) := by
      rcases hrs with h | ⟨rfl,rfl⟩
      · exact crossoverArcBridgeResponse_eq_alternatingSeries r s h d m f
      · simpa only [zero_mul] using crossoverArcBridgeResponse_zero_eq_alternatingSeries d m f
    rw [hPath,← mul_assoc,← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F crossoverArcWeightedBridgePair crossoverArcWeightedBridgeWord
    ring
  simp_rw [hWind]
  rw [crossoverArc_tsum_integral_tsum_comm F (integrable_crossoverArcWeightedBridgePair hT'.le d (r*s))
    (summable_integral_norm_crossoverArcWeightedBridgePair hT' d (r*s))]
  have hM (n : ℕ) (reverse : Bool) : Summable (fun m : ℤ ↦ ∫ f,W n m reverse f ∂μ) := by
    have hAbs : Summable (fun m : ℤ ↦ ∫ f,‖W n m reverse f‖ ∂μ) := by
      have hInj : Function.Injective (fun m : ℤ ↦ (n,m)) :=
        fun _ _ h ↦ congrArg (Prod.snd : ℕ×ℤ→ℤ) h
      have hAbsOne : Summable (fun m : ℤ ↦ (1:ℝ)^n*(∫ f,‖W n m reverse f‖ ∂μ)) :=
        (summable_integral_norm_crossoverArcWeightedBridgeWord hT' (R:=1)
          zero_le_one d reverse).comp_injective hInj
      simpa only [one_pow,one_mul] using hAbsOne
    exact hAbs.of_norm_bounded (fun m ↦ norm_integral_le_integral_norm (W n m reverse))
  apply tsum_congr
  intro n
  have hTerm (m : ℤ) : (∫ f,F n m f ∂μ)=(r*s)^n*
      ((∫ f,W n m false f ∂μ)+(∫ f,W n m true f ∂μ)) := by
    change (∫ f,(r*s)^n*(W n m false f+W n m true f) ∂μ)=_
    rw [integral_const_mul,integral_add
      (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT'.le d n m false).1
      (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT'.le d n m true).1]
  calc
    _ = ∑' m : ℤ, (r*s)^n*((∫ f,W n m false f ∂μ)+(∫ f,W n m true f ∂μ)) :=
      tsum_congr hTerm
    _ = _ := by
      rw [tsum_mul_left,(hM n false).tsum_add (hM n true)]
      exact congrArg ((r*s)^n*·)
        (crossoverArcBridgeAverageCoefficient_sum_eq_shortArcCoefficient hT hd hd₁ n)

end NHBandPoisson
