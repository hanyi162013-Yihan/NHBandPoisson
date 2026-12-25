module

public import NHBandPoisson.CrossoverCompactBridgeMarginals
public import NHBandPoisson.GinibreSpectralHeatTimeContinuity
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! At an interior time the compact bridge marginal has a heat-kernel
density and converges in total variation as the two durations vary. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

def crossoverCompactBridgeMarginalDensity (k : ℕ) (s t : ℝ)
    (u : ComplexUnitary (Fin k)) : ℝ≥0∞ :=
  (ginibreSpectralHeatKernel k (s+t) 1)⁻¹*
    (ginibreSpectralHeatKernel k s u*ginibreSpectralHeatKernel k t u⁻¹)

theorem measurable_crossoverCompactBridgeMarginalDensity (k : ℕ) (s t : ℝ) :
    Measurable (crossoverCompactBridgeMarginalDensity k s t) := by
  unfold crossoverCompactBridgeMarginalDensity
  exact measurable_const.mul ((measurable_ginibreSpectralHeatKernel k s).mul
    ((measurable_ginibreSpectralHeatKernel k t).comp measurable_inv))

theorem lintegral_crossoverCompactBridgeMarginalDensity (k : ℕ) {s t : ℝ}
    (hs : 0<s) (ht : 0<t) :
    (∫⁻ u,crossoverCompactBridgeMarginalDensity k s t u ∂complexUnitaryHaar (Fin k))=1 := by
  let p := ginibreSpectralHeatKernel k
  have h : Measurable (fun u : G[k] ↦ p s u*p t u⁻¹) :=
    (measurable_ginibreSpectralHeatKernel k s).mul ((measurable_ginibreSpectralHeatKernel k t).comp measurable_inv)
  change (∫⁻ u,(p (s+t) 1)⁻¹*(p s u*p t u⁻¹) ∂H[k])=1
  rw [lintegral_const_mul _ h]
  have hId := ginibreKernelConvolutionSemigroup_spectralHeat k s t hs ht (1:G[k])
  simp only [mul_one] at hId
  rw [hId,ENNReal.inv_mul_cancel (ginibreSpectralHeatKernel_one_pos _ (add_pos hs ht)).ne'
    (ginibreSpectralHeatKernel_ne_top _ _ _)]

set_option maxHeartbeats 5500000 in
theorem map_crossover_compactBridge_prefixProduct (k m n : ℕ) {τ : ℝ} (hτ : 0<τ) :
    let V (x : Fin (m+1+n+1)→ComplexUnitary (Fin k)) := ginibreOrderedFinProduct
      (fun i : Fin (m+1) ↦ x (Fin.castSucc (Fin.castAdd n i)))
    (ginibreSpectralHeatBridge k τ (m+1+n)).map V=
      (complexUnitaryHaar (Fin k)).withDensity
        (crossoverCompactBridgeMarginalDensity k ((m+1:ℝ)*τ) ((n+1:ℝ)*τ)) := by
  intro V
  let s := (m+1:ℝ)*τ
  let t := (n+1:ℝ)*τ
  let p := ginibreSpectralHeatKernel k
  have hV : Measurable V := (measurable_ginibreOrderedFinProduct _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc (Fin.castAdd n i)))
  have hT : (((m+1+n:ℕ)+1:ℝ)*τ)=s+t := by
    unfold s t
    push_cast
    ring
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hV]
  have h := lintegral_crossover_compactBridge_prefixProduct k m n hτ f hf
  dsimp only at h
  rw [hT] at h
  rw [h,lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverCompactBridgeMarginalDensity k _ _) hf]
  have hf' : Measurable (fun u : G[k] ↦ f u*p t u⁻¹) :=
    hf.mul ((measurable_ginibreSpectralHeatKernel k t).comp measurable_inv)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreSpectralHeatKernel k s) hf']
  have hg : Measurable (fun u : G[k] ↦ p s u*(f u*p t u⁻¹)) :=
    (measurable_ginibreSpectralHeatKernel k s).mul hf'
  change (p (s+t) 1)⁻¹*(∫⁻ u,p s u*(f u*p t u⁻¹) ∂H[k])=_
  rw [← lintegral_const_mul _ hg]
  exact lintegral_congr (fun u ↦ by
    simp only [Pi.mul_apply,crossoverCompactBridgeMarginalDensity,p,s,t]
    ac_rfl)

private theorem crossoverCompactBridgeMarginalDensity_eq_ofReal {s t : ℝ}
    (hs : 0<s) (ht : 0<t) (u : G[k]) :
    crossoverCompactBridgeMarginalDensity k s t u=
      ENNReal.ofReal (ginibreUnitaryHeatReal k s u*ginibreUnitaryHeatReal k t u⁻¹/
        ginibreUnitaryHeatReal k (s+t) 1) := by
  have hd : 0<ginibreUnitaryHeatReal k (s+t) (1:G[k]) :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos _ (add_pos hs ht))
  unfold crossoverCompactBridgeMarginalDensity ginibreSpectralHeatKernel
  rw [ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_mul (ginibreUnitaryHeatReal_nonneg s hs u),div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 5500000 in
theorem tendsto_tvDist_crossoverCompactBridgeMarginal (k : ℕ)
    (s t : ℕ→ℝ) {s₀ t₀ : ℝ} (hs : ∀ n,0<s n) (ht : ∀ n,0<t n) (hs₀ : 0<s₀) (ht₀ : 0<t₀)
    (hS : Tendsto s atTop (𝓝 s₀)) (hT : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n ↦ tvDist
      ((complexUnitaryHaar (Fin k)).withDensity (crossoverCompactBridgeMarginalDensity k (s n) (t n)))
      ((complexUnitaryHaar (Fin k)).withDensity (crossoverCompactBridgeMarginalDensity k s₀ t₀)))
      atTop (𝓝 0) := by
  refine tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one H[k]
    (fun n ↦ crossoverCompactBridgeMarginalDensity k (s n) (t n))
    (crossoverCompactBridgeMarginalDensity k s₀ t₀)
    (fun _ ↦ measurable_crossoverCompactBridgeMarginalDensity _ _ _)
    (measurable_crossoverCompactBridgeMarginalDensity _ _ _)
    (fun n ↦ lintegral_crossoverCompactBridgeMarginalDensity k (hs n) (ht n))
    (lintegral_crossoverCompactBridgeMarginalDensity k hs₀ ht₀) ?_
  apply ae_of_all
  intro u
  have hG (v : G[k]) {r₀ : ℝ} (hr₀ : 0<r₀) {r : ℕ→ℝ} (h : Tendsto r atTop (𝓝 r₀)) :
      Tendsto (fun n ↦ ginibreUnitaryHeatReal k (r n) v) atTop (𝓝 (ginibreUnitaryHeatReal k r₀ v)) :=
    (continuousAt_ginibreUnitaryHeatReal_joint k (r₀,v) hr₀).tendsto.comp (h.prodMk_nhds tendsto_const_nhds)
  have hD : 0<ginibreUnitaryHeatReal k (s₀+t₀) (1:G[k]) :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos _ (add_pos hs₀ ht₀))
  have h := ((hG u hs₀ hS).mul (hG u⁻¹ ht₀ hT)).div (hG 1 (add_pos hs₀ ht₀) (hS.add hT)) hD.ne'
  have hv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [← crossoverCompactBridgeMarginalDensity_eq_ofReal hs₀ ht₀ u] at hv
  exact hv.congr (fun n ↦ (crossoverCompactBridgeMarginalDensity_eq_ofReal (hs n) (ht n) u).symm)

end NHBandPoisson
