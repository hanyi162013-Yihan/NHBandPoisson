module

public import NHBandPoisson.CrossoverCompactBridgeTwoMarginals

/-! Consecutive compact bridge increments have a normalized joint Haar
density. Its total variation continuity applies at any positive durations. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactBridgeJointDensity (k : ℕ) (s t r : ℝ) (u : G[k] × G[k]) : ℝ≥0∞ :=
  (ginibreSpectralHeatKernel k (s+t+r) 1)⁻¹ *
    ((ginibreSpectralHeatKernel k s u.1 * ginibreSpectralHeatKernel k t u.2) *
      ginibreSpectralHeatKernel k r (u.1*u.2)⁻¹)

theorem measurable_crossoverCompactBridgeJointDensity (k : ℕ) (s t r : ℝ) :
    Measurable (crossoverCompactBridgeJointDensity k s t r) := by
  unfold crossoverCompactBridgeJointDensity
  exact measurable_const.mul
    (((measurable_ginibreSpectralHeatKernel k s).comp measurable_fst |>.mul
      ((measurable_ginibreSpectralHeatKernel k t).comp measurable_snd)).mul
      ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_fst.mul measurable_snd).inv))

theorem lintegral_crossoverCompactBridgeJointDensity (k : ℕ) {s t r : ℝ}
    (hs : 0<s) (ht : 0<t) (hr : 0<r) :
    (∫⁻ u, crossoverCompactBridgeJointDensity k s t r u ∂H[k].prod H[k])=1 := by
  let p := ginibreSpectralHeatKernel k
  let F (u : G[k] × G[k]) := (p s u.1*p t u.2)*p r (u.1*u.2)⁻¹
  have hF : Measurable F :=
    (((measurable_ginibreSpectralHeatKernel k s).comp measurable_fst).mul
      ((measurable_ginibreSpectralHeatKernel k t).comp measurable_snd)).mul
        ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_fst.mul measurable_snd).inv)
  change (∫⁻ u,(p (s+t+r) 1)⁻¹*F u ∂H[k].prod H[k])=1
  rw [lintegral_const_mul _ hF,lintegral_prod F hF.aemeasurable]
  have hInner (u : G[k]) : (∫⁻ v, F (u,v) ∂H[k])=p s u*p (t+r) u⁻¹ := by
    have hMeas : Measurable (fun v : G[k] ↦ p t v*p r (u*v)⁻¹) :=
      (measurable_ginibreSpectralHeatKernel k t).mul
        ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_const.mul measurable_id).inv)
    simp only [F,mul_assoc]
    rw [lintegral_const_mul _ hMeas]
    simp_rw [mul_inv_rev]
    have h := ginibreKernelConvolutionSemigroup_spectralHeat k t r ht hr u⁻¹
    exact congrArg (p s u * ·) h
  simp_rw [hInner]
  have hOuter := ginibreKernelConvolutionSemigroup_spectralHeat k s (t+r) hs (add_pos ht hr) (1:G[k])
  simp only [mul_one] at hOuter
  change (p (s+t+r) 1)⁻¹ * (∫⁻ u,p s u*p (t+r) u⁻¹ ∂H[k])=1
  change (∫⁻ u,p s u*p (t+r) u⁻¹ ∂H[k])=p (s+(t+r)) 1 at hOuter
  rw [hOuter,add_assoc,ENNReal.inv_mul_cancel (ginibreSpectralHeatKernel_one_pos _
    (add_pos hs (add_pos ht hr))).ne' (ginibreSpectralHeatKernel_ne_top _ _ _)]

set_option maxHeartbeats 6000000 in
theorem map_crossover_compactBridge_twoPrefixProducts (k a b n : ℕ) {τ : ℝ} (hτ : 0<τ) :
    let m := (a+1)+(b+1)
    let V (x : Fin (m+n+1)→G[k]) :=
      (ginibreOrderedFinProduct (fun i : Fin (a+1) ↦ x (Fin.castSucc (Fin.castAdd n (Fin.castAdd (b+1) i)))),
       ginibreOrderedFinProduct (fun i : Fin (b+1) ↦ x (Fin.castSucc (Fin.castAdd n (Fin.natAdd (a+1) i)))))
    (ginibreSpectralHeatBridge k τ (m+n)).map V =
      (H[k].prod H[k]).withDensity
        (crossoverCompactBridgeJointDensity k ((a+1:ℝ)*τ) ((b+1:ℝ)*τ) ((n+1:ℝ)*τ)) := by
  intro m V
  let s := (a+1:ℝ)*τ
  let t := (b+1:ℝ)*τ
  let r := (n+1:ℝ)*τ
  let p := ginibreSpectralHeatKernel k
  have hV : Measurable V :=
    ((measurable_ginibreOrderedFinProduct _).comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (Fin.castSucc (Fin.castAdd n (Fin.castAdd (b+1) i))))).prodMk
      ((measurable_ginibreOrderedFinProduct _).comp (measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (Fin.castSucc (Fin.castAdd n (Fin.natAdd (a+1) i)))))
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hV]
  have h := lintegral_crossover_compactBridge_twoPrefixProducts k a b n hτ f hf
  dsimp only at h
  change (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (m+n))=
    (p (s+t+r) 1)⁻¹*∫⁻ u : G[k]×G[k],f u*p r (u.1*u.2)⁻¹
      ∂(H[k].withDensity (p s)).prod (H[k].withDensity (p t)) at h
  rw [h,prod_withDensity (measurable_ginibreSpectralHeatKernel k s) (measurable_ginibreSpectralHeatKernel k t)]
  have hP : Measurable (fun u : G[k]×G[k] ↦ p s u.1*p t u.2) :=
    ((measurable_ginibreSpectralHeatKernel k s).comp measurable_fst).mul
      ((measurable_ginibreSpectralHeatKernel k t).comp measurable_snd)
  have hQ : Measurable (fun u : G[k]×G[k] ↦ f u*p r (u.1*u.2)⁻¹) :=
    hf.mul ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_fst.mul measurable_snd).inv)
  rw [lintegral_withDensity_eq_lintegral_mul _ hP hQ,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverCompactBridgeJointDensity k _ _ _) hf,
    ← lintegral_const_mul _ (hP.mul hQ)]
  exact lintegral_congr fun u ↦ by
    simp only [Pi.mul_apply,crossoverCompactBridgeJointDensity,p,s,t,r]
    ac_rfl

private theorem crossoverCompactBridgeJointDensity_eq_ofReal (k : ℕ) {s t r : ℝ}
    (hs : 0<s) (ht : 0<t) (hr : 0<r) (u : G[k]×G[k]) :
    crossoverCompactBridgeJointDensity k s t r u =
      ENNReal.ofReal ((ginibreUnitaryHeatReal k s u.1*ginibreUnitaryHeatReal k t u.2)*
        ginibreUnitaryHeatReal k r (u.1*u.2)⁻¹ / ginibreUnitaryHeatReal k (s+t+r) 1) := by
  have hd : 0<ginibreUnitaryHeatReal k (s+t+r) (1:G[k]) :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos _ (add_pos (add_pos hs ht) hr))
  have h₁ := ginibreUnitaryHeatReal_nonneg s hs u.1
  have h₂ := ginibreUnitaryHeatReal_nonneg t ht u.2
  unfold crossoverCompactBridgeJointDensity ginibreSpectralHeatKernel
  rw [ENNReal.ofReal_div_of_pos hd,ENNReal.ofReal_mul (mul_nonneg h₁ h₂),
    ENNReal.ofReal_mul h₁,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 6500000 in
theorem tendsto_tvDist_crossoverCompactBridgeJoint (k : ℕ)
    (s t r : ℕ→ℝ) {s₀ t₀ r₀ : ℝ}
    (hs : ∀ j,0<s j) (ht : ∀ j,0<t j) (hr : ∀ j,0<r j)
    (hs₀ : 0<s₀) (ht₀ : 0<t₀) (hr₀ : 0<r₀)
    (hS : Tendsto s atTop (𝓝 s₀)) (hT : Tendsto t atTop (𝓝 t₀)) (hR : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun j ↦ tvDist
      ((H[k].prod H[k]).withDensity (crossoverCompactBridgeJointDensity k (s j) (t j) (r j)))
      ((H[k].prod H[k]).withDensity (crossoverCompactBridgeJointDensity k s₀ t₀ r₀)))
        atTop (𝓝 0) := by
  refine tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one (H[k].prod H[k])
    (fun j ↦ crossoverCompactBridgeJointDensity k (s j) (t j) (r j))
    (crossoverCompactBridgeJointDensity k s₀ t₀ r₀)
    (fun _ ↦ measurable_crossoverCompactBridgeJointDensity _ _ _ _)
    (measurable_crossoverCompactBridgeJointDensity _ _ _ _)
    (fun j ↦ lintegral_crossoverCompactBridgeJointDensity k (hs j) (ht j) (hr j))
    (lintegral_crossoverCompactBridgeJointDensity k hs₀ ht₀ hr₀) ?_
  apply ae_of_all
  intro u
  have hG (v : G[k]) {q₀ : ℝ} (hq₀ : 0<q₀) {q : ℕ→ℝ} (hq : Tendsto q atTop (𝓝 q₀)) :
      Tendsto (fun j ↦ ginibreUnitaryHeatReal k (q j) v) atTop (𝓝 (ginibreUnitaryHeatReal k q₀ v)) :=
    (continuousAt_ginibreUnitaryHeatReal_joint k (q₀,v) hq₀).tendsto.comp
      (hq.prodMk_nhds tendsto_const_nhds)
  have hd : 0<ginibreUnitaryHeatReal k (s₀+t₀+r₀) (1:G[k]) :=
    ENNReal.ofReal_pos.mp (ginibreSpectralHeatKernel_one_pos _ (add_pos (add_pos hs₀ ht₀) hr₀))
  have h := (((hG u.1 hs₀ hS).mul (hG u.2 ht₀ hT)).mul (hG (u.1*u.2)⁻¹ hr₀ hR)).div
    (hG 1 (add_pos (add_pos hs₀ ht₀) hr₀) ((hS.add hT).add hR)) hd.ne'
  have hv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  rw [← crossoverCompactBridgeJointDensity_eq_ofReal k hs₀ ht₀ hr₀ u] at hv
  exact hv.congr fun j ↦ (crossoverCompactBridgeJointDensity_eq_ofReal k (hs j) (ht j) (hr j) u).symm

end NHBandPoisson
