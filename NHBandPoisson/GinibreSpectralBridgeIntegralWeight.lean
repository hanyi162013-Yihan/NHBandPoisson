module

public import NHBandPoisson.GinibreSpectralBridgeExit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrating against the normalized spectral heat bridge is exactly
a product heat-weight integral over the closed Haar increments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)

private theorem ginibreClosedBridgeWeight_eq_prod {n : ℕ} (p : ℝ → G → ℝ≥0∞)
    (τ : ℝ) (x : Fin n → G) :
    ginibreClosedBridgeWeight p τ x=∏ i, p τ (ginibreClosedIncrements x i) := by
  unfold ginibreClosedBridgeWeight ginibreBridgeTailWeight
  rw [Fin.prod_univ_castSucc]
  simp only [ginibreClosedIncrements,Fin.snoc_castSucc,Fin.snoc_last,one_mul]

set_option maxHeartbeats 1800000 in
theorem integral_ginibreSpectralHeatBridge_eq_weighted (k₀ n : ℕ) {τ : ℝ} (hτ : 0<τ)
    (F : (Fin (n+1) → ComplexUnitary (Fin k₀)) → ℂ) (hF : Measurable F) :
    (ginibreUnitarySpectralHeatPeak k₀ ((n+1:ℝ)*τ):ℂ)*
      (∫ u, F u ∂ginibreSpectralHeatBridge k₀ τ n) =
      ∫ x : Fin n → ComplexUnitary (Fin k₀),
        ((∏ i, ginibreUnitaryHeatReal k₀ τ (ginibreClosedIncrements x i)):ℝ)*
          F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin n ↦ complexUnitaryHaar (Fin k₀)) := by
  let U := ComplexUnitary (Fin k₀)
  let μ := Measure.pi (fun _ : Fin n ↦ complexUnitaryHaar (Fin k₀))
  let p := ginibreSpectralHeatKernel k₀
  let h := ginibreUnitaryHeatReal k₀ τ
  let c := @ginibreClosedIncrements U _ n
  let t := (n+1:ℝ)*τ
  let d := ginibreUnitarySpectralHeatPeak k₀ t
  let Q (x : Fin n → U) := ginibreClosedBridgeWeight p τ x
  have hT : 0<t := by unfold t; positivity
  have hd : 0<d := ginibreUnitarySpectralHeatPeak_pos k₀ t hT
  have hc : Measurable c := measurable_ginibreClosedIncrements n
  have hQ := measurable_ginibreClosedBridgeWeight (measurable_ginibreSpectralHeatKernel k₀ τ) n
  have hQ' (x : Fin n → U) : Q x=ENNReal.ofReal (∏ i, h (c x i)) := by
    rw [show Q x=∏ i, p τ (c x i) from ginibreClosedBridgeWeight_eq_prod p τ x]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ ginibreUnitaryHeatReal_nonneg τ hτ (c x i))]
    rfl
  have hFin : ∀ᵐ x ∂μ, Q x<⊤ :=
    ae_of_all _ fun x ↦ by rw [hQ']; exact ENNReal.ofReal_lt_top
  have hRe (x : Fin n → U) : (Q x).toReal=∏ i, h (c x i) := by
    rw [hQ',ENNReal.toReal_ofReal (Finset.prod_nonneg
      (fun i _ ↦ ginibreUnitaryHeatReal_nonneg τ hτ (c x i)))]
  have hD : ((p t (1:U))⁻¹).toReal=d⁻¹ := by
    rw [ENNReal.toReal_inv,ginibreSpectralHeatKernel_one_toReal k₀ t hT]
  change (d:ℂ)*(∫ u, F u ∂((p t (1:U))⁻¹ • (μ.withDensity Q).map c)) = _
  rw [integral_smul_measure,hD,integral_map hc.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hQ hFin]
  simp only [Complex.real_smul]
  rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hd.ne',Complex.ofReal_one,one_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change ((Q x).toReal:ℂ)*F (c x)=((∏ i, h (c x i)):ℝ)*F (c x)
    rw [hRe]

end NHBandPoisson
