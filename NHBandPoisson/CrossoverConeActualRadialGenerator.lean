module

public import NHBandPoisson.CrossoverConeActualEulerFourthBound
public import NHBandPoisson.CrossoverConeSortedSpectrumMeasurable

/-! The actual positive cone transition has the radial generator
on bounded Borel tests which are locally smooth at a simple spectrum. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => Fin k → ℝ

set_option maxHeartbeats 2400000 in
theorem tendsto_crossoverFreeWeylEulerCoordinateLaw_cutoff_error (k : ℕ)
    (F G : E[k+1] → ℝ) (hF : Measurable F) (hG : Measurable G)
    {C D : ℝ} (hC : ∀ u, ‖F u‖ ≤ C) (hD : ∀ u, ‖G u‖ ≤ D)
    (hEqual : F =ᶠ[𝓝 0] G) :
    Tendsto (fun T ↦ ((∫ u, F u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) -
      (∫ u, G u ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]))) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨B,hB⟩ := exists_crossoverFreeWeylNormalizedEulerCoordinateLaw_fourth_le k
  obtain ⟨r,hr,hNear⟩ := Metric.mem_nhds_iff.mp hEqual
  let q := (C+D)/r^4
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hq : 0 ≤ q := by unfold q; positivity
  have hPoint (u : E[k+1]) : ‖F u - G u‖ ≤ q * ‖u‖^4 := by
    by_cases hu : ‖u‖ < r
    · have he : F u = G u := hNear (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
      rw [he,sub_self,norm_zero]
      positivity
    · have hR : r^4 ≤ ‖u‖^4 := pow_le_pow_left₀ hr.le (le_of_not_gt hu) 4
      calc
        _ ≤ ‖F u‖ + ‖G u‖ := norm_sub_le _ _
        _ ≤ C+D := add_le_add (hC u) (hD u)
        _ = q*r^4 := (div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hR hq
  have hUpper : ∀ᶠ T : ℝ in 𝓝[>] (0:ℝ), T < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hLim : Tendsto (fun T : ℝ ↦ (q*B)*T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,mul_zero] using hId.const_mul (q*B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
  filter_upwards [self_mem_nhdsWithin,hUpper] with T hT h₁
  have hT₀ : 0 < T := hT
  obtain ⟨hL,hBd⟩ := hB hT₀ h₁.le
  let μ := (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])
  let ν := (crossoverFreeWeylNormalizedEulerCoordinateLaw T k : Measure E[k+1])
  let S : E[k+1] →L[ℝ] E[k+1] := Real.sqrt T • ContinuousLinearMap.id ℝ E[k+1]
  have hS : Measurable S := S.continuous.measurable
  have hμ : μ = ν.map S := by
    unfold μ
    rw [crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
    rfl
  have hF₁ : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  have hG₁ : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable D (ae_of_all _ hD)
  have hScale (u : E[k+1]) : ‖S u‖^4 = T^2*‖u‖^4 := by
    change ‖Real.sqrt T • u‖ ^ 4 = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      show (Real.sqrt T)^4 = ((Real.sqrt T)^2)^2 by ring,Real.sq_sqrt hT₀.le]
  have hWeight : Integrable (fun u : E[k+1] ↦ q*T^2*‖u‖^4) ν :=
    (hL.integrable_norm_pow (by decide)).const_mul _
  have hDifference : ‖(∫ u, F u ∂μ) - (∫ u, G u ∂μ)‖ ≤ q*T^2*B := by
    rw [← integral_sub hF₁ hG₁]
    apply (norm_integral_le_integral_norm _).trans
    let H (u : E[k+1]) := ‖F u - G u‖
    have hH : Measurable H := (hF.sub hG).norm
    change (∫ u, H u ∂μ) ≤ _
    rw [hμ,integral_map hS.aemeasurable hH.aestronglyMeasurable]
    have hHS : Integrable (fun u ↦ H (S u)) ν := by
      have hI : Integrable H μ := (hF₁.sub hG₁).norm
      rw [hμ] at hI
      exact (integrable_map_measure hH.aestronglyMeasurable hS.aemeasurable).mp hI
    calc
      _ ≤ ∫ u, q*T^2*‖u‖^4 ∂ν := by
        apply integral_mono hHS hWeight
        intro u
        have ht := hPoint (S u)
        rw [hScale] at ht
        simpa only [mul_assoc] using ht
      _ = (q*T^2) * ∫ u, ‖u‖^4 ∂ν := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hBd (by positivity)
  change ‖((∫ u, F u ∂μ) - (∫ u, G u ∂μ)) / T‖ ≤ _
  rw [norm_div,Real.norm_of_nonneg hT₀.le,div_le_iff₀ hT₀]
  convert hDifference using 1
  ring

theorem tendsto_crossoverConeActualStep_radial_generator (k : ℕ) (f : Y[k+1] → ℝ) {x : Y[k+1]}
    (hx : StrictMono x) (hf : ContDiffAt ℝ 3 f x) (hm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun T ↦ ((∫ u, crossoverConeSpectralEulerTest f x u
      ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - f x) / T)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  let F := crossoverConeSpectralEulerTest f x
  obtain ⟨G,hG,hSupp,hNear,hGen⟩ := exists_crossoverConeActualStep_radial_generator k f hx hf
  obtain ⟨D,hD⟩ := hSupp.exists_bound_of_continuousOn hG.continuous.continuousOn
  have hD' (u : E[k+1]) : ‖G u‖ ≤ max 0 D := by
    by_cases hu : u ∈ tsupport G
    · exact (hD u hu).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu,norm_zero]
      exact le_max_left _ _
  have hF : Measurable F := measurable_crossoverConeSpectralEulerTest k f hm x
  have hF₀ : F 0 = f x := by
    unfold F crossoverConeSpectralEulerTest
    rw [show WithLp.ofLp (0 : E[k+1]) = 0 from rfl,crossoverConeDiagonalIncrementGram_zero,
      crossoverConeSortedLogSpectrum_diagonal hx]
  have hG₀ : G 0 = f x := hNear.eq_of_nhds.trans hF₀
  have hErr := tendsto_crossoverFreeWeylEulerCoordinateLaw_cutoff_error k F G hF hG.continuous.measurable
    (fun u ↦ hC _) hD' hNear.symm
  rw [hG₀] at hGen
  simpa only [zero_add] using (hErr.add hGen).congr (fun T ↦ by ring)

theorem tendsto_crossoverFreeWeylConeTerminalLaw_radial_generator (k : ℕ) (f : Y[k+1] → ℝ)
    {x : Y[k+1]} (hx : StrictMono x) (hf : ContDiffAt ℝ 3 f x) (hm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    let A := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
      ((∫ P, f (crossoverConeSortedLogSpectrum ((A * P) * Aᴴ))
        ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) - f x) / T else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * crossoverConeRadialLaplacian f x)) := by
  intro A
  let : BorelSpace M[k+1] := inferInstanceAs (BorelSpace (Fin (k+1) → Fin (k+1) → ℂ))
  let H (P : M[k+1]) := f (crossoverConeSortedLogSpectrum P)
  let F (u : E[k+1]) := crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)
  let G (P : M[k+1]) := (A*P)*Aᴴ
  have hH : Measurable H := hm.comp (measurable_crossoverConeSortedLogSpectrum (k+1))
  have hF : Measurable F := measurable_crossoverConeDiagonalIncrementGram_coordinates k x
  have hG : Measurable G := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  apply (tendsto_crossoverConeActualStep_radial_generator k f hx hf hm hC).congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  rw [dite_eq_left hT₀]
  have h := crossoverFreeWeylEulerCoordinateLaw_map_diagonal_gram hT₀ k x
  change (crossoverFreeWeylEulerCoordinateLaw T k).map F = (crossoverFreeWeylConeTerminalLaw hT₀ k).map G at h
  have hEq := congrArg (fun ν : ProbabilityMeasure M[k+1] ↦ ∫ p, H p ∂(ν : Measure M[k+1])) h
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    integral_map hF.aemeasurable hH.aestronglyMeasurable,integral_map hG.aemeasurable hH.aestronglyMeasurable] at hEq
  change ((∫ u, H (F u) ∂(crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1])) - f x) / T = _
  rw [hEq]

end NHBandPoisson
