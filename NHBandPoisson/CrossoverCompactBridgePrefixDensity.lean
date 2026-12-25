module

public import NHBandPoisson.CrossoverCompactBridgeMarginals
public import NHBandPoisson.GinibreFiniteProductDensity

/-! The lattice bridge law on a proper prefix is the independent heat
walk weighted by the remaining time's normalized return kernel. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactBridgeReturnDensity (k : ℕ) (r T : ℝ) (u : G[k]) : ℝ≥0∞ :=
  (ginibreSpectralHeatKernel k T 1)⁻¹*ginibreSpectralHeatKernel k r u⁻¹

theorem measurable_crossoverCompactBridgeReturnDensity (k : ℕ) (r T : ℝ) :
    Measurable (crossoverCompactBridgeReturnDensity k r T) :=
  measurable_const.mul ((measurable_ginibreSpectralHeatKernel k r).comp measurable_inv)

set_option maxHeartbeats 12000000 in
theorem map_crossoverCompactBridge_prefix (k m n : ℕ) {t : ℝ} (ht : 0<t) :
    let P (x : Fin (m+n+1)→G[k]) (i : Fin m) := x (Fin.castSucc (Fin.castAdd n i))
    let r := (n+1:ℝ)*t
    let T := ((m+n+1:ℕ):ℝ)*t
    let μ := Measure.pi (fun _ : Fin m ↦ H[k].withDensity (ginibreSpectralHeatKernel k t))
    (ginibreSpectralHeatBridge k t (m+n)).map P =
      μ.withDensity (crossoverCompactBridgeReturnDensity k r T ∘ ginibreOrderedFinProduct) := by
  intro P r T μ
  let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
  let hη : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let : ∀ _ : Fin m,SigmaFinite η := fun _ ↦ inferInstance
  let p := ginibreSpectralHeatKernel k
  let W : (Fin m→G[k])→ℝ≥0∞ := crossoverCompactBridgeReturnDensity k r T ∘ ginibreOrderedFinProduct
  let w (x : Fin m→G[k]) := ∏ i,p t (x i)
  let base := Measure.pi (fun _ : Fin m ↦ H[k])
  have hw : Measurable w := Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k t).comp (measurable_pi_apply i)
  have hW : Measurable W :=
    (measurable_crossoverCompactBridgeReturnDensity k r T).comp (measurable_ginibreOrderedFinProduct _)
  have hμ : μ=base.withDensity w :=
    pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ measurable_ginibreSpectralHeatKernel k t)
  have hP : Measurable P := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hP,lintegral_withDensity_eq_lintegral_mul _ hW hg,hμ,
    lintegral_withDensity_eq_lintegral_mul _ hw (hW.mul hg)]
  have h := lintegral_ginibreNormalizedClosedBridge_prefix_eq H[k] p
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k) ht m n g hg
  change (∫⁻ x,g (P x) ∂ginibreSpectralHeatBridge k t (m+n)) =
    (p (((m+n:ℕ)+1:ℝ)*t) 1)⁻¹*(∫⁻ x,(g x*w x)*p r (ginibreOrderedFinProduct x)⁻¹ ∂base) at h
  have hTest : Measurable (fun x : Fin m→G[k] ↦ g x*w x*p r (ginibreOrderedFinProduct x)⁻¹) :=
    (hg.mul hw).mul ((measurable_ginibreSpectralHeatKernel k r).comp (measurable_ginibreOrderedFinProduct _).inv)
  rw [h,← lintegral_const_mul _ hTest]
  apply lintegral_congr
  intro x
  simp only [W,Function.comp_apply,crossoverCompactBridgeReturnDensity,T,Nat.cast_succ,Pi.mul_apply,p]
  ac_rfl

end NHBandPoisson
