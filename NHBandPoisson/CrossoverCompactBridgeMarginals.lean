module

public import NHBandPoisson.GinibreIndependentHeatProducts
public import NHBandPoisson.GinibreProductHaarChart

/-! The spectral heat steps give the exact fixed-time marginal of the
underlying compact bridge. Convolving the steps retains the terminal
heat-kernel factor at the remaining time. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_ginibreNormalizedClosedBridge_prefix_eq
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [SigmaFinite μ] (p : ℝ→G→ℝ≥0∞)
    (hMeas : ∀ t : ℝ,Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (m n : ℕ) (g : (Fin m→G)→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x,g (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
      ∂ginibreNormalizedClosedBridge μ p τ (m+n)) =
      (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹ *
        ∫⁻ x : Fin m→G,(g x*∏ i,p τ (x i))*p ((n+1:ℝ)*τ) (ginibreOrderedFinProduct x)⁻¹
          ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  let F (x : Fin (m+n+1)→G) := g (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
  let ν := Measure.pi (fun _ : Fin (m+n) ↦ μ)
  let D : (Fin (m+n)→G)→ℝ≥0∞ := ginibreClosedBridgeWeight p τ
  let A := (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹
  have hF : Measurable F := hg.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc (Fin.castAdd n i)))
  have hFD : F ∘ ginibreClosedIncrements = fun x ↦ g (ginibreBridgePrefix x) := by
    funext x
    simp only [F,Function.comp_apply,ginibreClosedIncrements,Fin.snoc_castSucc]
    rfl
  change (∫⁻ x,F x ∂A • (ν.withDensity D).map ginibreClosedIncrements)=_
  rw [lintegral_smul_measure,lintegral_map hF (measurable_ginibreClosedIncrements _)]
  change A*(∫⁻ x,(F ∘ ginibreClosedIncrements) x ∂ν.withDensity D)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreClosedBridgeWeight (hMeas τ) _)
    (hF.comp (measurable_ginibreClosedIncrements _)),hFD]
  have hSwap : (∫⁻ x,D x*g (ginibreBridgePrefix x) ∂ν)=
      ∫⁻ x,g (ginibreBridgePrefix x)*D x ∂ν := lintegral_congr fun x ↦ mul_comm _ _
  change A*(∫⁻ x,D x*g (ginibreBridgePrefix x) ∂ν)=_
  rw [hSwap]
  exact congrArg (A*·) (lintegral_ginibreClosedBridgePrefix μ p hMeas hSG hτ m n g hg)

set_option maxHeartbeats 4500000 in
theorem lintegral_crossover_compactBridge_prefixProduct (k m n : ℕ) {τ : ℝ} (hτ : 0<τ)
    (f : ComplexUnitary (Fin k)→ℝ≥0∞) (hf : Measurable f) :
    let T := (((m+1+n:ℕ)+1:ℝ)*τ)
    let s := (m+1:ℝ)*τ
    let t := (n+1:ℝ)*τ
    let p := ginibreSpectralHeatKernel k
    let V (x : Fin (m+1+n+1)→ComplexUnitary (Fin k)) := ginibreOrderedFinProduct
      (fun i : Fin (m+1) ↦ x (Fin.castSucc (Fin.castAdd n i)))
    (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (m+1+n))=
      (p T 1)⁻¹*∫⁻ u,f u*p t u⁻¹ ∂(complexUnitaryHaar (Fin k)).withDensity (p s) := by
  intro T s t p V
  let G := ComplexUnitary (Fin k)
  let μ := complexUnitaryHaar (Fin k)
  let P := @ginibreOrderedFinProduct G _ (m+1)
  let g (x : Fin (m+1)→G) := f (P x)
  let h (u : G) := f u*p t u⁻¹
  have hg : Measurable g := hf.comp (measurable_ginibreOrderedFinProduct _)
  have hh : Measurable h := hf.mul ((measurable_ginibreSpectralHeatKernel k t).comp measurable_inv)
  let _ : IsProbabilityMeasure (μ.withDensity (p τ)) := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let _ : ∀ _ : Fin (m+1),SigmaFinite (μ.withDensity (p τ)) := fun _ ↦ inferInstance
  have hD : (Measure.pi (fun _ : Fin (m+1) ↦ μ.withDensity (p τ)))=
      (Measure.pi (fun _ : Fin (m+1) ↦ μ)).withDensity (fun x ↦ ∏ i,p τ (x i)) :=
    pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ measurable_ginibreSpectralHeatKernel k τ)
  have hMeas : Measurable (fun x : Fin (m+1)→G ↦ ∏ i,p τ (x i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (measurable_ginibreSpectralHeatKernel k τ).comp (measurable_pi_apply i)
  have hPre := lintegral_ginibreNormalizedClosedBridge_prefix_eq μ p
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k)
    hτ (m+1) n g hg
  change (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (m+1+n))=
    (p T 1)⁻¹*∫⁻ x : Fin (m+1)→G,(g x*∏ i,p τ (x i))*p t (P x)⁻¹
      ∂Measure.pi (fun _ : Fin (m+1) ↦ μ) at hPre
  rw [hPre]
  refine congrArg ((p T 1)⁻¹ * ·) ?_
  calc
    _ = ∫⁻ x : Fin (m+1)→G,h (P x) ∂Measure.pi (fun _ : Fin (m+1) ↦ μ.withDensity (p τ)) := by
      have hTest : Measurable (fun x : Fin (m+1)→G ↦ h (P x)) :=
        hh.comp (measurable_ginibreOrderedFinProduct _)
      rw [hD,lintegral_withDensity_eq_lintegral_mul _ hMeas hTest]
      exact lintegral_congr fun x ↦ by
        simp only [Pi.mul_apply,g,h]
        ac_rfl
    _ = _ := lintegral_ginibreSpectralHeatStep_orderedProduct k m hτ h hh

end NHBandPoisson
