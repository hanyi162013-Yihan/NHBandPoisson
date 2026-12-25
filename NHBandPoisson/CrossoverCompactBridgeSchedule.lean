module

public import NHBandPoisson.CrossoverCompactBridgeJointLimit
public import NHBandPoisson.GinibreIndependentHeatProducts

/-! At any finite positive-time schedule, the compact heat bridge
has a normalized density with a common terminal return factor. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactBridgeScheduleDensity (k : ℕ) {n : ℕ}
    (s : Fin n→ℝ) (r : ℝ) (u : Fin n→G[k]) : ℝ≥0∞ :=
  (ginibreSpectralHeatKernel k ((∑ i,s i)+r) 1)⁻¹ *
    ((∏ i,ginibreSpectralHeatKernel k (s i) (u i))*
      ginibreSpectralHeatKernel k r (ginibreOrderedFinProduct u)⁻¹)

theorem measurable_crossoverCompactBridgeScheduleDensity (k : ℕ) {n : ℕ}
    (s : Fin n→ℝ) (r : ℝ) :
    Measurable (crossoverCompactBridgeScheduleDensity k s r) := by
  unfold crossoverCompactBridgeScheduleDensity
  exact measurable_const.mul ((Finset.measurable_fun_prod _ (fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k (s i)).comp (measurable_pi_apply i))).mul
      ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_ginibreOrderedFinProduct n).inv))

set_option maxHeartbeats 5500000 in
theorem lintegral_crossoverCompactBridgeScheduleDensity (k n : ℕ)
    (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) {r : ℝ} (hr : 0<r) :
    (∫⁻ u,crossoverCompactBridgeScheduleDensity k s r u
      ∂Measure.pi (fun _ : Fin (n+1) ↦ H[k]))=1 := by
  let p := ginibreSpectralHeatKernel k
  let r₀ := ∑ i,s i
  have hr₀ : 0<r₀ := Finset.sum_pos (fun i _ ↦ hs i) Finset.univ_nonempty
  let ν := Measure.pi (fun _ : Fin (n+1) ↦ H[k])
  let η (i : Fin (n+1)) := H[k].withDensity (p (s i))
  let F (u : G[k]) := p r u⁻¹
  let P (u : Fin (n+1)→G[k]) := ∏ i,p (s i) (u i)
  let Q := F ∘ @ginibreOrderedFinProduct G[k] _ (n+1)
  have hF : Measurable F := (measurable_ginibreSpectralHeatKernel k r).comp measurable_inv
  have hP : Measurable P := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k (s i)).comp (measurable_pi_apply i)
  have hQ : Measurable Q := hF.comp (measurable_ginibreOrderedFinProduct _)
  let _ : ∀ i,IsProbabilityMeasure (η i) := fun i ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (hs i)
  let _ : ∀ i,SigmaFinite (η i) := fun _ ↦ inferInstance
  have hPi : Measure.pi η=ν.withDensity P :=
    pi_withDensity_eq_withDensity_fin _ _ (fun i ↦ measurable_ginibreSpectralHeatKernel k (s i))
  have hMass : (∫⁻ u,P u*Q u ∂ν)=p (r₀+r) 1 := calc
    _ = ∫⁻ u,Q u ∂Measure.pi η := by
      rw [hPi,lintegral_withDensity_eq_lintegral_mul _ hP hQ]
      rfl
    _ = ∫⁻ u,F u ∂H[k].withDensity (p r₀) :=
      lintegral_ginibreHeatSemigroup_schedule_orderedProduct H[k] p
        (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k)
        (fun _ ht ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ ht) n s hs F hF
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreSpectralHeatKernel k r₀) hF]
      have h := ginibreKernelConvolutionSemigroup_spectralHeat k r₀ r hr₀ hr (1:G[k])
      simpa only [Pi.mul_apply,F,mul_one,p] using h
  change (∫⁻ u,(p (r₀+r) 1)⁻¹*(P u*Q u) ∂ν)=1
  have hPQ : Measurable (fun u ↦ P u*Q u) := hP.mul hQ
  rw [lintegral_const_mul _ hPQ,hMass,
    ENNReal.inv_mul_cancel (ginibreSpectralHeatKernel_one_pos _ (add_pos hr₀ hr)).ne'
      (ginibreSpectralHeatKernel_ne_top _ _ _)]

set_option maxHeartbeats 3600000 in
theorem tendsto_ginibreSpectralHeatKernel_of_time (k : ℕ)
    (v : G[k]) {a : ℝ} (ha : 0<a) {t : ℕ→ℝ} (ht : Tendsto t atTop (𝓝 a)) :
    Tendsto (fun j ↦ ginibreSpectralHeatKernel k (t j) v) atTop
      (𝓝 (ginibreSpectralHeatKernel k a v)) := by
  let f (p : ℝ×G[k]) := ginibreSpectralHeatKernel k p.1 p.2
  have hf : ContinuousAt f (a,v) := continuousAt_ginibreSpectralHeatKernel_joint k (a,v) ha
  have hArg : Tendsto (fun j ↦ (t j,v)) atTop (𝓝 (a,v)) :=
    ht.prodMk_nhds tendsto_const_nhds
  simpa only [f,Function.comp_def] using hf.tendsto.comp hArg

set_option maxHeartbeats 6200000 in
theorem tendsto_tvDist_crossoverCompactBridgeSchedule (k n : ℕ)
    (s : ℕ→Fin (n+1)→ℝ) (r : ℕ→ℝ) (s₀ : Fin (n+1)→ℝ) {r₀ : ℝ}
    (hs : ∀ j i,0<s j i) (hr : ∀ j,0<r j) (hs₀ : ∀ i,0<s₀ i) (hr₀ : 0<r₀)
    (hS : Tendsto s atTop (𝓝 s₀)) (hR : Tendsto r atTop (𝓝 r₀)) :
    let μ := Measure.pi (fun _ : Fin (n+1) ↦ H[k])
    Tendsto (fun j ↦ tvDist (μ.withDensity (crossoverCompactBridgeScheduleDensity k (s j) (r j)))
      (μ.withDensity (crossoverCompactBridgeScheduleDensity k s₀ r₀))) atTop (𝓝 0) := by
  intro μ
  refine tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one μ _ _
    (fun j ↦ measurable_crossoverCompactBridgeScheduleDensity _ (s j) (r j))
    (measurable_crossoverCompactBridgeScheduleDensity _ s₀ r₀)
    (fun j ↦ lintegral_crossoverCompactBridgeScheduleDensity k n (s j) (hs j) (hr j))
    (lintegral_crossoverCompactBridgeScheduleDensity k n s₀ hs₀ hr₀) ?_
  apply ae_of_all
  intro u
  let p := ginibreSpectralHeatKernel k
  have hSj (i : Fin (n+1)) : Tendsto (fun j ↦ s j i) atTop (𝓝 (s₀ i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hS
  have ht₀ : 0<(∑ i,s₀ i)+r₀ := add_pos
    (Finset.sum_pos (fun i _ ↦ hs₀ i) Finset.univ_nonempty) hr₀
  have hTot := (tendsto_finsetSum Finset.univ (fun i _ ↦ hSj i)).add hR
  have hK : Tendsto (fun j ↦ (p ((∑ i,s j i)+r j) 1)⁻¹) atTop
      (𝓝 ((p ((∑ i,s₀ i)+r₀) 1)⁻¹)) :=
    tendsto_inv_iff.2 (tendsto_ginibreSpectralHeatKernel_of_time k 1 ht₀ hTot)
  have hP := ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    (fun i _ ↦ tendsto_ginibreSpectralHeatKernel_of_time k (u i) (hs₀ i) (hSj i))
    (fun i _ ↦ ginibreSpectralHeatKernel_ne_top k (s₀ i) (u i))
  have hReturn := tendsto_ginibreSpectralHeatKernel_of_time k (ginibreOrderedFinProduct u)⁻¹ hr₀ hR
  have hQ := ENNReal.Tendsto.mul hP (Or.inr (ginibreSpectralHeatKernel_ne_top k _ _)) hReturn
    (Or.inr (ENNReal.prod_ne_top fun i _ ↦ ginibreSpectralHeatKernel_ne_top k (s₀ i) (u i)))
  have hF₀ : (p ((∑ i,s₀ i)+r₀) 1)⁻¹≠⊤ :=
    ENNReal.inv_ne_top.mpr (ginibreSpectralHeatKernel_one_pos _ ht₀).ne'
  have hQ₀ : (∏ i,p (s₀ i) (u i))*p r₀ (ginibreOrderedFinProduct u)⁻¹≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ ↦ ginibreSpectralHeatKernel_ne_top k _ _)
      (ginibreSpectralHeatKernel_ne_top k _ _)
  exact ENNReal.Tendsto.mul hK (Or.inr hQ₀) hQ (Or.inr hF₀)

end NHBandPoisson
