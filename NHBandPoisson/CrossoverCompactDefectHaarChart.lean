module

public import NHBandPoisson.CrossoverCompactHeatCoordinateVolume
public import NHBandPoisson.CrossoverCompactHeatGaussianDensity
public import NHBandPoisson.GinibreExponentialHaarRestrict
public import NHBandPoisson.GinibreHeatLocalEnvelope

/-! On a small chart the Haar law has its exact constant in
Frobenius coordinates and a quadratic density correction. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "I[" k "]" => Fin k × Fin k
local notation "V[" k "]" => (I[k] → ℝ)
local notation "U[" k "]" => ComplexUnitary (Fin k)

def crossoverCompactFrobeniusHaarDensity (k : ℕ) (r : ℝ) (x : V[k]) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2:ℝ)^(Fintype.card (FlagLowerEntry k))))⁻¹ *
    (Metric.ball (0 : V[k]) r).indicator ginibreNormalizedExponentialDensity
      (crossoverCompactHeatCoordinates (k := k) 1 x)

set_option maxHeartbeats 5500000 in
theorem exists_crossoverCompactFrobeniusHaarChart_density (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ s ∧ 0 < B ∧
      let E := @ginibreHermitianCoordinateExp k
      let C := crossoverCompactHeatCoordinates (k := k) 1
      let S := Metric.ball (0 : V[k]) r
      let ρ := crossoverCompactFrobeniusHaarDensity k r
      MeasurableSet (E '' S) ∧ Measurable ρ ∧
      (volume.withDensity ρ).map (E ∘ C) = (complexUnitaryHaar (Fin k)).restrict (E '' S) ∧
      ∀ x : V[k], ρ x ≤ (C ⁻¹' S).indicator
        (fun y => ENNReal.ofReal (ginibreFlatCompactVolumeConstant k) *
          ENNReal.ofReal (Real.exp (B * ∑ p, (y p)^2))) x := by
  obtain ⟨r₀, hr₀, hInj, hρ₀, _, _, hMap₀⟩ := exists_ginibreLocalExponentialDensity k
  obtain ⟨B, r₁, hB, hr₁, hLog⟩ := exists_abs_log_ginibreExponentialChartDensity_sub_le_sq k
  obtain ⟨r₂, hr₂, _, hArea⟩ := exists_ginibreExponentialChart_haar k
  let r := min s (min r₀ (min r₁ r₂))
  let E := @ginibreHermitianCoordinateExp k
  let C := crossoverCompactHeatCoordinates (k := k) 1
  let S := Metric.ball (0 : V[k]) r
  let S₀ := Metric.ball (0 : V[k]) r₀
  let ρ := ginibreLocalExponentialDensity (k := k) r₀
  let μ := complexUnitaryHaar (Fin k)
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSub : S ⊆ S₀ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hE : Measurable E := measurable_ginibreHermitianCoordinateExp
  have hImage : MeasurableSet (E '' S) :=
    (hArea S hS (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).1
  let d := ENNReal.ofReal ((2:ℝ)^(Fintype.card (FlagLowerEntry k)))
  let D := @ginibreNormalizedExponentialDensity k
  let R := S.indicator D
  let F := crossoverCompactFrobeniusHaarDensity k r
  have hRconv : R = S.indicator ρ := by
    ext x
    by_cases hx : x ∈ S
    · have hx₀ : x ∈ Metric.ball (0 : V[k]) r₀ := hSub hx
      simp only [R, indicator_of_mem hx, ρ, ginibreLocalExponentialDensity, indicator_of_mem hx₀, D]
    · simp only [R, indicator_of_notMem hx]
  have hR : Measurable R := hRconv.symm ▸ hρ₀.indicator hS
  have hCc : Continuous C := by unfold C crossoverCompactHeatCoordinates; fun_prop
  have hF : Measurable F := measurable_const.mul (hR.comp hCc.measurable)
  have hCscale : (volume : Measure V[k]).map C = d • volume := by
    rw [show C = crossoverCompactHeatCoordinates (k := k) 1 from rfl,
      map_crossoverCompactHeatCoordinates_volume (by norm_num : (0:ℝ)<1)]
    simp only [Real.sqrt_one, mul_one, prod_crossoverCompactFrobeniusWeight, inv_inv, d]
  have hd₀ : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hd₁ : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCtrans (g : V[k] → ℝ≥0∞) (hg : Measurable g) : (∫⁻ x, g x) = d⁻¹ * ∫⁻ x, g (C x) := by
    rw [← lintegral_map hg hCc.measurable, hCscale, lintegral_smul_measure]
    change _ = d⁻¹ * (d * _)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hd₀ hd₁, one_mul]
  have hMap : (volume.withDensity F).map (E ∘ C) = μ.restrict (E '' S) := by
    apply Measure.ext_of_lintegral _
    intro f hf
    let I : U[k] → ℝ≥0∞ := (E '' S).indicator f
    have hI : Measurable I := hf.indicator hImage
    have hPull : (∫⁻ u in E '' S, f u ∂μ) =
        ∫⁻ x, S.indicator (fun y => ginibreNormalizedExponentialDensity y * f (E y)) x := by
      calc
        _ = ∫⁻ u, I u ∂μ.restrict (E '' S₀) := by
          dsimp only [I]
          rw [lintegral_indicator hImage, Measure.restrict_restrict hImage,
            inter_eq_left.mpr (Set.image_mono hSub)]
        _ = ∫⁻ x, I (E x) ∂(volume : Measure V[k]).withDensity ρ := by
          rw [← hMap₀, lintegral_map hI hE]
        _ = _ := by
          have hρ : Measurable ρ := hρ₀
          have hIE : Measurable (fun x => I (E x)) := hI.comp hE
          rw [lintegral_withDensity_eq_lintegral_mul _ hρ hIE]
          apply lintegral_congr
          intro x
          change ρ x * I (E x) = S.indicator (fun y => ginibreNormalizedExponentialDensity y * f (E y)) x
          by_cases hx : x ∈ S
          · have hx₀ : x ∈ Metric.ball (0 : V[k]) r₀ := hSub hx
            simp only [ρ, ginibreLocalExponentialDensity, indicator_of_mem hx₀,
              I, indicator_of_mem (Set.mem_image_of_mem E hx), indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            by_cases hx₀ : x ∈ S₀
            · have hEx : E x ∉ E '' S := by
                rintro ⟨y,hy,he⟩
                exact hx ((hInj (hSub hy) hx₀ he) ▸ hy)
              rw [show I (E x) = 0 from indicator_of_notMem hEx _, mul_zero]
            · have h0 : x ∉ Metric.ball (0 : V[k]) r₀ := hx₀
              rw [show ρ x = 0 from indicator_of_notMem h0 _, zero_mul]
    have hPull' : (∫⁻ u in E '' S, f u ∂μ) = ∫⁻ x, R x * f (E x) := by
      rw [hPull]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, show R x = D x from indicator_of_mem hx _]
      · rw [indicator_of_notMem hx, show R x = 0 from indicator_of_notMem hx _, zero_mul]
    rw [lintegral_map hf (hE.comp hCc.measurable)]
    have hMeas : Measurable (fun x => f ((E ∘ C) x)) := hf.comp (hE.comp hCc.measurable)
    rw [lintegral_withDensity_eq_lintegral_mul _ hF hMeas, hPull']
    have h := hCtrans (fun x => R x * f (E x)) (hR.mul (hf.comp hE))
    rw [h, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hd₀)]
    apply lintegral_congr
    intro x
    change (d⁻¹ * R (C x)) * f (E (C x)) = d⁻¹ * (R (C x) * f (E (C x)))
    exact mul_assoc _ _ _
  refine ⟨r,B,lt_min hs (lt_min hr₀ (lt_min hr₁ hr₂)),min_le_left _ _,hB,hImage,hF,hMap,?_⟩
  have hNorm (x : V[k]) : ‖C x‖ ≤ Real.sqrt (∑ p, (x p)^2) := by
    simpa only [Real.sqrt_one, one_mul] using norm_crossoverCompactHeatCoordinates_le 1 x
  have hD₀ : D 0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (ginibreCayleyUnitaryMeasure_univ_ne_zero k)) ENNReal.ofReal_ne_top
  have hD0 : d⁻¹ * D 0 = ENNReal.ofReal (ginibreFlatCompactVolumeConstant k) := by
    have h := ginibreNormalizedExponentialDensity_zero_eq_flatCompactConstant k
    rw [← h, ← ENNReal.ofReal_toReal hD₀]
    unfold d
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  intro x
  change d⁻¹ * R (C x) ≤ (C ⁻¹' S).indicator (fun y =>
    ENNReal.ofReal (ginibreFlatCompactVolumeConstant k) *
      ENNReal.ofReal (Real.exp (B * ∑ p, (y p)^2))) x
  by_cases hx : C x ∈ S
  · have hxr : ‖C x‖ < r := by simpa only [S,Metric.mem_ball,dist_zero_right] using hx
    have hxc : ‖C x‖ < r₁ := hxr.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hx' : x ∈ C ⁻¹' S := hx
    rw [indicator_of_mem hx', show R (C x) = D (C x) from indicator_of_mem hx _]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hNorm x) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hSq
    obtain ⟨hPos,hL⟩ := hLog (C x) hxc
    have hZero : 0 < ginibreExponentialChartDensity (0 : V[k]) := by
      rw [ginibreExponentialChartDensity_zero]; positivity
    have hBound : ginibreExponentialChartDensity (C x) ≤ ginibreExponentialChartDensity (0 : V[k]) *
        Real.exp (B * ∑ p, (x p)^2) := by
      rw [← Real.exp_log hPos, ← Real.exp_log hZero, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := (le_abs_self _).trans (hL.trans (mul_le_mul_of_nonneg_left hSq hB.le))
      linarith only [h]
    have hWeight : D (C x) ≤ D 0 * ENNReal.ofReal (Real.exp (B * ∑ p, (x p)^2)) := by
      unfold D ginibreNormalizedExponentialDensity
      rw [mul_assoc, ← ENNReal.ofReal_mul hZero.le]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hBound)
    exact (mul_le_mul' le_rfl hWeight).trans_eq (by rw [← mul_assoc, hD0])
  · rw [show R (C x) = 0 from indicator_of_notMem hx _, mul_zero]
    exact bot_le

end NHBandPoisson
