module

public import NHBandPoisson.GinibreBridgeCyclicWindow
public import NHBandPoisson.GinibreCausalAngularMoments

/-! Each truncated cubic sum on a short cyclic window has a linear
variance bound under the closed bridge, conditional on the step log moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem memLp_and_integral_sq_ginibreBridgeAngularWindow_le
    (k : ℕ) (p : ℝ → ComplexUnitary (Fin k) → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C) (m n : ℕ)
    (hWindow : ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ))
    (hUpper : (p ((n+1:ℝ)*τ) 1).toReal≤C/(((n+1:ℝ)*τ)^q))
    (hLower : c/((((m+n:ℕ)+1:ℝ)*τ)^q)≤(p (((m+n:ℕ)+1:ℝ)*τ) 1).toReal)
    (ζ : ComplexUnitary (Fin k) → Matrix (Fin k) (Fin k) ℂ) (hζ : Measurable ζ)
    (hProb : IsProbabilityMeasure ((complexUnitaryHaar (Fin k)).withDensity (p τ)))
    {v a r : ℝ} (hv : 0≤v) (ha : |a|≤r) (hhalf : 1/2≤r) (hr : r<1)
    (N : ℕ) (s : Fin (m+n+1)) (S : Finset (Fin m)) (hS : ∀ i∈S, N ≤ i.val) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    let ρ := η.map ζ
    MeasurePreserving (fun z : Matrix (Fin k) (Fin k) ℂ ↦ -z) ρ ρ →
    MemLp id 6 ρ → eLpNorm id 6 ρ≤ENNReal.ofReal v →
    let ν := ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (m+n)
    let e := ginibreCyclicWindowIndex (show m ≤ m+n+1 by omega) s
    let F (x : Fin (m+n+1) → ComplexUnitary (Fin k)) :=
      ∑ i ∈ S, ginibreCyclicAngularCubic a N (ζ ∘ x) (e i)
    MemLp F 2 ν ∧ (∫ x, (F x)^2 ∂ν) ≤
      ((C/c)*3^q)*((m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹)) := by
  intro η ρ hNeg hMom hNorm ν e F
  let M := Matrix (Fin k) (Fin k) ℂ
  let G := ComplexUnitary (Fin k)
  have : IsProbabilityMeasure η := hProb
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hζ.aemeasurable).2 inferInstance
  let P := Measure.pi (fun _ : Fin m ↦ ρ)
  let Q := Measure.pi (fun _ : Fin m ↦ η)
  let A (z : Fin m → M) := ∑ i ∈ S, ginibreCausalAngularCubic a N z i
  let Z (u : Fin m → G) : Fin m → M := ζ ∘ u
  have hA : Measurable A := Finset.measurable_fun_sum _ fun i _ ↦
    measurable_ginibreCausalAngularCubic a N i
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hP : MeasurePreserving Z Q P := ⟨hZ,Measure.pi_map_pi (fun _ ↦ hζ.aemeasurable)⟩
  have hEq (x : Fin (m+n+1) → G) : F x = A (Z (x ∘ e)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ginibreCyclicAngularCubic_eq_causalWindow _ s a N (ζ ∘ x) i (hS i hi)
  let U (x : Fin (m+n+1) → G) : Fin m → G := x ∘ e
  have hU : Measurable U := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  have hF : Measurable F := by
    rw [show F = A ∘ Z ∘ U from funext hEq]
    exact hA.comp (hZ.comp hU)
  let V := (m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹)
  let D := (C/c)*3^q
  have hV : 0 ≤ V := by unfold V; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hProd : MemLp A 2 P ∧ (∫ z, (A z)^2 ∂P) ≤ V :=
    memLp_and_integral_sq_finsetSum_ginibreCausalAngularCubic_le hNeg hMom hv hNorm ha hhalf hr N S
  have hA₀ : 0 ≤ᵐ[P] fun z ↦ (A z)^2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hI := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hProd.1
  have hFin := (hasFiniteIntegral_iff_ofReal hA₀).mp hI.hasFiniteIntegral
  have hL : (∫⁻ z, ENNReal.ofReal ((A z)^2) ∂P) ≤ ENNReal.ofReal V := by
    rw [← ENNReal.ofReal_toReal hFin.ne,
      ← integral_eq_lintegral_of_nonneg_ae hA₀ (hA.pow_const 2).aestronglyMeasurable]
    exact ENNReal.ofReal_le_ofReal hProd.2
  have hTest : Measurable (fun z ↦ ENNReal.ofReal ((A z)^2)) :=
    ENNReal.measurable_ofReal.comp (hA.pow_const 2)
  have hWin := lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak k p hMeas hSG hSym hFinite
    hτ hq hc hC m n hWindow hUpper hLower s
    (fun u ↦ ENNReal.ofReal ((A (Z u))^2)) (hTest.comp hZ)
  have hF₀ : 0 ≤ᵐ[ν] fun x ↦ (F x)^2 := ae_of_all _ fun _ ↦ sq_nonneg _
  have hDom : (∫⁻ x, ENNReal.ofReal ((F x)^2) ∂ν) ≤ ENNReal.ofReal (D*V) := by
    rw [ENNReal.ofReal_mul hD]
    simp only [hEq]
    refine hWin.trans ?_
    rw [hP.lintegral_comp hTest]
    exact mul_le_mul_right hL _
  have hFA := (hF.pow_const 2).aestronglyMeasurable (μ:=ν)
  have hIF : Integrable (fun x ↦ (F x)^2) ν :=
    ⟨hFA,(hasFiniteIntegral_iff_ofReal hF₀).mpr (hDom.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hIF,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hF₀ hFA]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hDom).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hD hV))

end NHBandPoisson
