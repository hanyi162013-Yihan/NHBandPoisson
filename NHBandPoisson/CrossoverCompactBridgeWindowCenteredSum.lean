module

public import NHBandPoisson.CrossoverCompactBridgeProperWindow
public import NHBandPoisson.IndependentCenteredSumMoments

/-! Under the positive-time compact bridge, a centered one-step
score on a proper window has a variance bound proportional to the
window length and the one-step second moment under free heat. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 18000000 in
theorem exists_memLp_and_integral_sq_crossoverCompactBridgeCenteredWindow_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) :
    ∃ D>0,∀ {t : ℝ},0<t → ∀ (l m : ℕ) (hm : m≤l),
      l+1≤3*(l+1-m) → TMin≤(l+1:ℝ)*t → (l+1:ℝ)*t≤TMax →
      ∀ (start : Fin (l+1)) (f : G[k]→ℝ),Measurable f →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l+1)→G[k]) := ∑ i : Fin m,
        f (x (ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) start i))
      MemLp f 2 η → (∫ x,f x ∂η)=0 →
      MemLp Y 2 ν ∧ (∫ x,(Y x)^2 ∂ν)≤D*(m:ℝ)*(∫ x,(f x)^2 ∂η) := by
  have ha : 0<TMin/3 := by positivity
  have hAb : TMin/3≤TMax := by linarith only [hMin,hMax]
  obtain ⟨D,hD,hDom⟩ := exists_crossoverCompactBridge_window_bound k ha hAb
  refine ⟨D,hD,?_⟩
  intro t ht l m hm hShort hT₁ hT₂ start f hf η ν Y hLp hZero
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hShort' : m+n+1≤3*(n+1) := by omega
  have hR : TMin/3≤(n+1:ℝ)*t := by
    have hh : (((m+n:ℕ)+1):ℝ)≤3*(n+1:ℝ) := by exact_mod_cast hShort'
    have h := mul_le_mul_of_nonneg_right hh ht.le
    linarith only [hT₁,h]
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let P := Measure.pi (fun _ : Fin m ↦ η)
  let F (x : Fin m→G[k]) := ∑ i,f (x i)
  let e := ginibreCyclicWindowIndex (show m≤m+n+1 by omega) start
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  have hY : Measurable Y :=
    hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))
  have hF₂ := memLp_and_integral_sq_sum_pi_of_centered (I:=Fin m) hf hLp hZero
  have hFSq : (∫ x,(F x)^2 ∂P)=(m:ℝ)*(∫ x,(f x)^2 ∂η) := by
    simpa only [Fintype.card_fin] using hF₂.2
  let E := D*(m:ℝ)*(∫ x,(f x)^2 ∂η)
  have hE : 0≤E := mul_nonneg (mul_nonneg hD.le (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hUp := hDom t ht m n (by exact_mod_cast hShort') hR hT₂ start
    (fun x ↦ ENNReal.ofReal ((F x)^2)) ((hF.pow_const 2).ennreal_ofReal)
  have hRight : (∫⁻ x,ENNReal.ofReal ((F x)^2) ∂P)=ENNReal.ofReal ((m:ℝ)*(∫ x,(f x)^2 ∂η)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hF₂.1.aestronglyMeasurable).mp hF₂.1) (ae_of_all _ fun _ ↦ sq_nonneg _),hFSq]
  have hQ : (∫⁻ x,ENNReal.ofReal ((Y x)^2) ∂ν)≤ENNReal.ofReal E := by
    change (∫⁻ x,ENNReal.ofReal ((Y x)^2) ∂ν)≤
      ENNReal.ofReal D*(∫⁻ x,ENNReal.ofReal ((F x)^2) ∂P) at hUp
    rwa [hRight,← ENNReal.ofReal_mul hD.le,← mul_assoc] at hUp
  have hYnonneg : 0≤ᵐ[ν] fun x ↦ (Y x)^2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hYi : Integrable (fun x ↦ (Y x)^2) ν :=
    ⟨(hY.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hYnonneg).mpr
      (hQ.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hYi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hYnonneg (hY.pow_const 2).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq (ENNReal.toReal_ofReal hE)

end NHBandPoisson
