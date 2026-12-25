module

public import NHBandPoisson.CrossoverCholeskyDiagonalEndpointDensityKernel
public import NHBandPoisson.CrossoverContinuumOverlapKernel

/-! Cholesky diagonal bridges have all exponential supremum
moments, with an explicit bound for nonzero endpoints. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem norm_unitIntervalTime : ‖unitIntervalTime‖=1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le unitIntervalTime (by norm_num : (0:ℝ)≤1)).mpr
    intro t
    change ‖(t:ℝ)‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg t.2.1]
    exact t.2.2
  · have h := ContinuousMap.norm_coe_le_norm unitIntervalTime (1:unitInterval)
    simpa [unitIntervalTime] using h

theorem integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw (T a : ℝ) :
    Integrable (fun f : P ↦ Real.exp (a*‖f‖)) (crossoverCholeskyDiagonalBridgeLaw T:Measure P) := by
  let F (f : P) := (1/2:ℝ) • f
  let μ := (crossoverBrownianBridgePathLaw T:Measure P)
  let g (f : P) := Real.exp (a*‖f‖)
  have hF : Measurable F := by unfold F; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  change Integrable g (μ.map F)
  apply (integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mpr
  have h := integrable_exp_norm_crossoverBrownianBridgePathLaw T (a/2)
  convert h using 1
  funext f
  change Real.exp (a*‖(1/2:ℝ) • f‖)=Real.exp ((a/2)*‖f‖)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  congr 1
  ring

theorem integrable_and_integral_exp_norm_crossoverCholeskyDiagonalPinnedKernel
    (T y : ℝ) {a : ℝ} (ha : 0≤a) :
    Integrable (fun f : P ↦ Real.exp (a*‖f‖)) (crossoverCholeskyDiagonalPinnedKernel T y) ∧
      (∫ f : P,Real.exp (a*‖f‖) ∂crossoverCholeskyDiagonalPinnedKernel T y)≤
        Real.exp (a*|y|)*(∫ f : P,Real.exp (a*‖f‖) ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let F (f : P) := f+y • unitIntervalTime
  let g (f : P) := Real.exp (a*‖f‖)
  have hF : Measurable F := measurable_id.add_const _
  have hg : Continuous g := by unfold g; fun_prop
  have hI : Integrable g μ := integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T a
  have hLe (f : P) : g (F f)≤Real.exp (a*|y|)*g f := by
    have hN : ‖F f‖≤‖f‖+|y| := by
      unfold F
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_unitIntervalTime,Real.norm_eq_abs,mul_one])
    unfold g
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hN ha]
  have hDom : Integrable (fun f ↦ Real.exp (a*|y|)*g f) μ := hI.const_mul _
  have hGF : Integrable (g ∘ F) μ :=
    hDom.mono' (hg.measurable.comp hF).aestronglyMeasurable
      (ae_of_all _ fun f ↦ by
        change ‖Real.exp (a*‖F f‖)‖≤_
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hLe f)
  rw [crossoverCholeskyDiagonalPinnedKernel_apply]
  change Integrable g (μ.map F) ∧ (∫ f,g f ∂μ.map F)≤_
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mpr hGF,?_⟩
  rw [integral_map hF.aemeasurable hg.aestronglyMeasurable,← integral_const_mul]
  exact integral_mono hGF hDom hLe

theorem lintegral_exp_norm_crossoverCholeskyDiagonalEndpointDensityKernel_le
    (T v y : ℝ) {a : ℝ} (ha : 0≤a) :
    (∫⁻ f : P,ENNReal.ofReal (Real.exp (a*‖f‖)) ∂crossoverCholeskyDiagonalEndpointDensityKernel T v y)≤
      gaussianPDF (T*v) (T/4).toNNReal y*ENNReal.ofReal (Real.exp (a*|y|))*
        (∫⁻ f : P,ENNReal.ofReal (Real.exp (a*‖f‖)) ∂(crossoverCholeskyDiagonalBridgeLaw T:Measure P)) := by
  let F (f : P) := Real.exp (a*‖f‖)
  let μ := (crossoverCholeskyDiagonalBridgeLaw T:Measure P)
  let K := crossoverCholeskyDiagonalPinnedKernel T y
  have hμ : Integrable F μ := integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T a
  obtain ⟨hK,hLe⟩ := integrable_and_integral_exp_norm_crossoverCholeskyDiagonalPinnedKernel T y ha
  have hF (p : P) : 0≤F p := Real.exp_nonneg _
  rw [crossoverCholeskyDiagonalEndpointDensityKernel_apply,lintegral_smul_measure,smul_eq_mul,mul_assoc]
  apply mul_le_mul' le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hK (ae_of_all _ hF),
    ← ofReal_integral_eq_lintegral_ofReal hμ (ae_of_all _ hF),← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hLe

end NHBandPoisson
