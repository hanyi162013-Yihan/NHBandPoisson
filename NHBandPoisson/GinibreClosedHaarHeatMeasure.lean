module

public import NHBandPoisson.GinibreSpectralBridgeIntegralWeight
public import NHBandPoisson.GinibreClosedAngularAbsoluteTransport

/-! The exact change of density from the Haar closure law to the
spectral heat bridge applies to the transported absolute likelihood. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "Ω" => (Fin (l+1)→G)

def ginibreClosedHaarIncrementMeasure (k l : ℕ) : Measure (Fin (l+1)→ComplexUnitary (Fin k)) :=
  (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).map ginibreClosedIncrements

def ginibreSpectralHeatPathWeight (τ : ℝ) (y : Ω) : ℝ≥0∞ :=
  ∏ i,ginibreSpectralHeatKernel k τ (y i)

theorem measurable_ginibreSpectralHeatPathWeight (τ : ℝ) :
    Measurable (ginibreSpectralHeatPathWeight (k:=k) (l:=l) τ) := by
  unfold ginibreSpectralHeatPathWeight
  exact Finset.measurable_fun_prod _ fun i _ ↦
    (measurable_ginibreSpectralHeatKernel k τ).comp (measurable_pi_apply i)

theorem ginibreSpectralHeatPathWeight_ne_top (τ : ℝ) (y : Ω) :
    ginibreSpectralHeatPathWeight τ y≠⊤ :=
  ENNReal.prod_ne_top (fun i _ ↦ ginibreSpectralHeatKernel_ne_top k τ (y i))

theorem ginibreSpectralHeatBridge_eq_closedHaar_withDensity (τ : ℝ) :
    let d := ginibreSpectralHeatKernel k ((l+1:ℝ)*τ) 1
    ginibreSpectralHeatBridge k τ l =
      d⁻¹ • (ginibreClosedHaarIncrementMeasure k l).withDensity (ginibreSpectralHeatPathWeight τ) := by
  intro d
  unfold ginibreSpectralHeatBridge ginibreNormalizedClosedBridge
  apply congrArg (d⁻¹ • ·)
  let μ := Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))
  let c := @ginibreClosedIncrements G _ l
  let w := ginibreSpectralHeatPathWeight (k:=k) (l:=l) τ
  let f : (Fin l→G)→ℝ≥0∞ := ginibreClosedBridgeWeight (ginibreSpectralHeatKernel k) τ
  have hf : Measurable f := measurable_ginibreClosedBridgeWeight (measurable_ginibreSpectralHeatKernel k τ) l
  have hw : Measurable w := measurable_ginibreSpectralHeatPathWeight τ
  have hc : Measurable c := measurable_ginibreClosedIncrements l
  have hEq (x : Fin l→G) : f x=w (c x) := by
    unfold f w ginibreSpectralHeatPathWeight ginibreClosedBridgeWeight ginibreBridgeTailWeight
    rw [Fin.prod_univ_castSucc]
    simp only [c,ginibreClosedIncrements,Fin.snoc_castSucc,Fin.snoc_last,one_mul]
  change (μ.withDensity f).map c=(μ.map c).withDensity w
  ext s hs
  rw [Measure.map_apply hc hs,withDensity_apply _ (hc hs),withDensity_apply _ hs,setLIntegral_map hs hw hc]
  exact lintegral_congr hEq

theorem ginibreClosedHaar_withDensity_eq_spectralHeatBridge {τ : ℝ} (hτ : 0<τ)
    (g : Ω→ℝ≥0∞) (hg : Measurable g)
    (hSupport : ∀ y,ginibreSpectralHeatPathWeight τ y=0 → g y=0) :
    let d := ginibreSpectralHeatKernel k ((l+1:ℝ)*τ) 1
    (ginibreClosedHaarIncrementMeasure k l).withDensity g =
      d • (ginibreSpectralHeatBridge k τ l).withDensity
        (fun y ↦ g y/ginibreSpectralHeatPathWeight τ y) := by
  intro d
  let w := ginibreSpectralHeatPathWeight (k:=k) (l:=l) τ
  let μ := ginibreClosedHaarIncrementMeasure k l
  have hw : Measurable w := measurable_ginibreSpectralHeatPathWeight τ
  have hd₀ : d≠0 := (ginibreSpectralHeatKernel_one_pos _ (by positivity : 0<(l+1:ℝ)*τ)).ne'
  have hd₁ : d≠⊤ := ginibreSpectralHeatKernel_ne_top _ _ _
  rw [ginibreSpectralHeatBridge_eq_closedHaar_withDensity]
  change μ.withDensity g=d • (d⁻¹ • μ.withDensity w).withDensity (fun y ↦ g y/w y)
  rw [withDensity_smul_measure,smul_smul,ENNReal.mul_inv_cancel hd₀ hd₁,one_smul]
  change μ.withDensity g=(μ.withDensity w).withDensity (g/w)
  rw [← withDensity_mul μ hw (hg.div hw)]
  apply congrArg (μ.withDensity ·)
  funext y
  change g y=w y*(g y/w y)
  by_cases h : w y=0
  · rw [h,hSupport y h,zero_mul]
  · rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel h (ginibreSpectralHeatPathWeight_ne_top τ y),mul_one]

end NHBandPoisson
