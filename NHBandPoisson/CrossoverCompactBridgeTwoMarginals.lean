module

public import NHBandPoisson.CrossoverCompactBridgeMarginalLimit

/-! Two adjacent blocks of compact heat increments can be convolved
independently before applying the common terminal return density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem map_ginibreSpectralHeatStep_orderedProduct (k n : ℕ) {τ : ℝ} (hτ : 0<τ) :
    (Measure.pi (fun _ : Fin (n+1) ↦
      H[k].withDensity (ginibreSpectralHeatKernel k τ))).map ginibreOrderedFinProduct =
      H[k].withDensity (ginibreSpectralHeatKernel k ((n+1:ℝ)*τ)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_ginibreOrderedFinProduct _)]
  exact lintegral_ginibreSpectralHeatStep_orderedProduct k n hτ f hf

set_option maxHeartbeats 6500000 in
theorem lintegral_crossover_compactBridge_twoPrefixProducts (k a b n : ℕ) {τ : ℝ} (hτ : 0<τ)
    (f : G[k]×G[k]→ℝ≥0∞) (hf : Measurable f) :
    let m := (a+1)+(b+1)
    let s := (a+1:ℝ)*τ
    let t := (b+1:ℝ)*τ
    let r := (n+1:ℝ)*τ
    let d := ginibreSpectralHeatKernel k (s+t+r) 1
    let P (x : Fin m→G[k]) :=
      (ginibreOrderedFinProduct (fun i : Fin (a+1) ↦ x (Fin.castAdd (b+1) i)),
       ginibreOrderedFinProduct (fun i : Fin (b+1) ↦ x (Fin.natAdd (a+1) i)))
    let V (x : Fin (m+n+1)→G[k]) := P (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
    (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (m+n))=
      d⁻¹*∫⁻ u : G[k]×G[k],f u*ginibreSpectralHeatKernel k r (u.1*u.2)⁻¹
        ∂(H[k].withDensity (ginibreSpectralHeatKernel k s)).prod
          (H[k].withDensity (ginibreSpectralHeatKernel k t)) := by
  intro m s t r d P V
  let p := ginibreSpectralHeatKernel k
  let μ := H[k]
  let η := μ.withDensity (p τ)
  let η₁ := Measure.pi (fun _ : Fin (a+1) ↦ η)
  let η₂ := Measure.pi (fun _ : Fin (b+1) ↦ η)
  let A := @ginibreOrderedFinProduct G[k] _ (a+1)
  let B := @ginibreOrderedFinProduct G[k] _ (b+1)
  let g (x : Fin m→G[k]) := f (P x)
  let F (u : G[k]×G[k]) := f u*p r (u.1*u.2)⁻¹
  let h (x : Fin m→G[k]) := g x*p r (ginibreOrderedFinProduct x)⁻¹
  have hTime : (((m+n:ℕ)+1:ℝ)*τ)=s+t+r := by
    unfold m s t r
    push_cast
    ring
  have hP : Measurable P :=
    ((measurable_ginibreOrderedFinProduct _).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castAdd (b+1) i))).prodMk
      ((measurable_ginibreOrderedFinProduct _).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.natAdd (a+1) i)))
  have hg : Measurable g := hf.comp hP
  have hh : Measurable h := hg.mul ((measurable_ginibreSpectralHeatKernel k r).comp
    (measurable_ginibreOrderedFinProduct m).inv)
  have hF : Measurable F := hf.mul ((measurable_ginibreSpectralHeatKernel k r).comp
    (measurable_fst.mul measurable_snd).inv)
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let _ : ∀ _ : Fin m,SigmaFinite η := fun _ ↦ inferInstance
  let _ : IsProbabilityMeasure η₂ := by unfold η₂; infer_instance
  have hD : (Measure.pi (fun _ : Fin m ↦ η))=
      (Measure.pi (fun _ : Fin m ↦ μ)).withDensity (fun x ↦ ∏ i,p τ (x i)) :=
    pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ measurable_ginibreSpectralHeatKernel k τ)
  have hMeas : Measurable (fun x : Fin m→G[k] ↦ ∏ i,p τ (x i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (measurable_ginibreSpectralHeatKernel k τ).comp (measurable_pi_apply i)
  have hPrefix := lintegral_ginibreNormalizedClosedBridge_prefix_eq μ p
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k) hτ m n g hg
  change (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (m+n))=
    (p (((m+n:ℕ)+1:ℝ)*τ) 1)⁻¹*
      ∫⁻ x : Fin m→G[k],(g x*∏ i,p τ (x i))*p r (ginibreOrderedFinProduct x)⁻¹
        ∂Measure.pi (fun _ : Fin m ↦ μ) at hPrefix
  rw [hPrefix,hTime]
  change d⁻¹*(∫⁻ x : Fin m→G[k],(g x*∏ i,p τ (x i))*p r (ginibreOrderedFinProduct x)⁻¹
    ∂Measure.pi (fun _ : Fin m ↦ μ))=_
  apply congrArg (d⁻¹ * ·)
  have hAppend := measurePreserving_ginibreFinAppend η (a+1) (b+1)
  have hCoarse : (η₁.prod η₂).map (Prod.map A B)=
      (μ.withDensity (p s)).prod (μ.withDensity (p t)) := by
    rw [← Measure.map_prod_map η₁ η₂ (measurable_ginibreOrderedFinProduct _) (measurable_ginibreOrderedFinProduct _)]
    rw [map_ginibreSpectralHeatStep_orderedProduct k a hτ,map_ginibreSpectralHeatStep_orderedProduct k b hτ]
  calc
    _ = ∫⁻ x,h x ∂Measure.pi (fun _ : Fin m ↦ η) := by
      rw [hD,lintegral_withDensity_eq_lintegral_mul _ hMeas hh]
      exact lintegral_congr fun x ↦ by
        simp only [h,Pi.mul_apply]
        ac_rfl
    _ = ∫⁻ z : (Fin (a+1)→G[k])×(Fin (b+1)→G[k]),h (Fin.append z.1 z.2) ∂η₁.prod η₂ :=
      (hAppend.lintegral_comp hh).symm
    _ = ∫⁻ z : (Fin (a+1)→G[k])×(Fin (b+1)→G[k]),F (Prod.map A B z) ∂η₁.prod η₂ := by
      apply lintegral_congr
      intro z
      have he : P (Fin.append z.1 z.2)=(A z.1,B z.2) := by
        simp only [P,A,B,Fin.append_left,Fin.append_right]
      simp only [h,g,F,he,ginibreOrderedFinProduct_append,A,B]
      exact rfl
    _ = _ := by
      rw [← hCoarse]
      exact (lintegral_map hF ((measurable_ginibreOrderedFinProduct _).prodMap
        (measurable_ginibreOrderedFinProduct _))).symm

end NHBandPoisson
