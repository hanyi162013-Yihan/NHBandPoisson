module

public import NHBandPoisson.CrossoverCompactBridgeSchedule
public import NHBandPoisson.CrossoverCompactHeatBlockOrder

/-! The actual closed spectral heat lattice law, read at any finite
schedule of lattice knots, has the compact heat bridge density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 7600000 in
theorem map_crossover_compactBridge_blockProducts (k m n : ℕ) (d : Fin m→ℕ)
    (hd : ∀ i,0<d i) {τ : ℝ} (hτ : 0<τ) :
    let L := ∑ i,d i
    let V (x : Fin (L+n+1)→G[k]) :=
      crossoverCompactHeatBlockProducts d (fun i ↦ x (Fin.castSucc (Fin.castAdd n i)))
    (ginibreSpectralHeatBridge k τ (L+n)).map V =
      (Measure.pi (fun _ : Fin m ↦ H[k])).withDensity
        (crossoverCompactBridgeScheduleDensity k (fun i ↦ (d i:ℝ)*τ) ((n+1:ℝ)*τ)) := by
  intro L V
  let p := ginibreSpectralHeatKernel k
  let μ := H[k]
  let η := μ.withDensity (p τ)
  let s (i : Fin m) := (d i:ℝ)*τ
  let r := (n+1:ℝ)*τ
  let t := (∑ i,s i)+r
  let P := crossoverCompactHeatBlockProducts (G:=G[k]) d
  have hP : Measurable P := measurable_crossoverCompactHeatBlockProducts d
  have hRead : Measurable (fun x : Fin (L+n+1)→G[k] ↦
      fun i : Fin L ↦ x (Fin.castSucc (Fin.castAdd n i))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc (Fin.castAdd n i))
  have hV : Measurable V := hP.comp hRead
  have ht : (((L+n:ℕ)+1:ℝ)*τ)=t := by
    unfold t s r L
    rw [← Finset.sum_mul]
    push_cast
    ring
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let _ : ∀ _ : Fin L,SigmaFinite η := fun _ ↦ inferInstance
  let _ : ∀ i : Fin m,IsProbabilityMeasure (μ.withDensity (p (s i))) :=
    fun i ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (mul_pos (Nat.cast_pos.mpr (hd i)) hτ)
  let _ : ∀ i : Fin m,SigmaFinite (μ.withDensity (p (s i))) := fun _ ↦ inferInstance
  let R (x : Fin L→G[k]) := ∏ i,p τ (x i)
  let U (y : Fin m→G[k]) := ∏ i,p (s i) (y i)
  let K (y : Fin m→G[k]) := p r (ginibreOrderedFinProduct y)⁻¹
  have hR : Measurable R := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k τ).comp (measurable_pi_apply i)
  have hU : Measurable U := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k (s i)).comp (measurable_pi_apply i)
  have hK : Measurable K := (measurable_ginibreSpectralHeatKernel k r).comp
    (measurable_ginibreOrderedFinProduct _).inv
  have hD : (Measure.pi (fun _ : Fin L ↦ η))=
      (Measure.pi (fun _ : Fin L ↦ μ)).withDensity R :=
    pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ measurable_ginibreSpectralHeatKernel k τ)
  have hE : (Measure.pi (fun i : Fin m ↦ μ.withDensity (p (s i))))=
      (Measure.pi (fun _ : Fin m ↦ μ)).withDensity U :=
    pi_withDensity_eq_withDensity_fin _ _ (fun i ↦ measurable_ginibreSpectralHeatKernel k (s i))
  have hMap := map_crossover_compactHeat_blockProducts k d hd hτ
  change (Measure.pi (fun _ : Fin L ↦ η)).map P =
    Measure.pi (fun i : Fin m ↦ μ.withDensity (p (s i))) at hMap
  apply Measure.ext_of_lintegral
  intro f hf
  let g (x : Fin L→G[k]) := f (P x)
  let F (y : Fin m→G[k]) := f y*K y
  have hF : Measurable F := hf.mul hK
  have hg : Measurable g := hf.comp hP
  have hFK : Measurable (fun x ↦ F (P x)) := hF.comp hP
  have hPrefix := lintegral_ginibreNormalizedClosedBridge_prefix_eq μ p
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k) hτ L n g hg
  change (∫⁻ x,f (V x) ∂ginibreSpectralHeatBridge k τ (L+n))=
    (p (((L+n:ℕ)+1:ℝ)*τ) 1)⁻¹*
      (∫⁻ x : Fin L→G[k],(g x*R x)*p r (ginibreOrderedFinProduct x)⁻¹
        ∂Measure.pi (fun _ : Fin L ↦ μ)) at hPrefix
  rw [lintegral_map hf hV,hPrefix,ht]
  let M := Measure.pi (fun _ : Fin m ↦ μ)
  have hFU : Measurable (fun y ↦ U y*F y) := hU.mul hF
  calc
    _ = (p t 1)⁻¹*(∫⁻ x,F (P x) ∂Measure.pi (fun _ : Fin L ↦ η)) := by
      rw [hD,lintegral_withDensity_eq_lintegral_mul _ hR hFK]
      apply congrArg ((p t 1)⁻¹ * ·)
      exact lintegral_congr fun x ↦ by
        change (f (P x)*R x)*p r (ginibreOrderedFinProduct x)⁻¹=
          R x*(f (P x)*p r (ginibreOrderedFinProduct (P x))⁻¹)
        rw [ginibreOrderedFinProduct_crossoverCompactHeatBlockProducts m d x]
        ac_rfl
    _ = (p t 1)⁻¹*(∫⁻ y,F y ∂M.withDensity U) := by
      rw [← lintegral_map hF hP,hMap,hE]
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hU hF,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_crossoverCompactBridgeScheduleDensity k _ _) hf]
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul _ hFU]
      exact lintegral_congr fun y ↦ by
        change (p t 1)⁻¹*(U y*(f y*K y))=((p t 1)⁻¹*(U y*K y))*f y
        ac_rfl

end NHBandPoisson
