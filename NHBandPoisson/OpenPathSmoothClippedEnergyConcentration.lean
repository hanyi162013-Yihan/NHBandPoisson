module

public import NHBandPoisson.OpenPathSmoothClippedEnergyGradient
public import NHBandPoisson.OpenPathFlatGaussianDualMoment
public import NHBandPoisson.OpenPathGaussianGradientEnvelope

/-! Rotation and the clipped fourth-power bound give the centered
energy exponential moment at the length-over-width scale. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson

theorem exists_integral_exp_centered_openPathSmoothClippedEnergyLogRatio_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {q W T : ℝ}, q ∈ Icc 0 1 → 0 < W → 0 < T →
      2 * T ≤ Real.sqrt W → Real.sqrt W * |q - 2 / 5| ≤ B →
      let f := openPathSmoothClippedEnergyLogRatio (n := n) q (2 / 5) W T
      let μ := openPathFlatQuadraticIncrementLaw (2 / 5) 1 n
      ∀ {D : ℝ}, (∀ x, |f x| ≤ D) → ∀ t : ℝ, K * t ^ 2 * T ^ 3 / W ≤ 1 →
      (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
        Real.exp (K * t ^ 2 * (((n + 1 : ℕ) : ℝ) / W)) := by
  let r : ℝ := 2 / 5
  let a := 2 * (1 - r) / 9
  let C := (1 / (2 * a)) * (Real.pi / 2) ^ 2
  have hC : 0 < C := by unfold C a r; positivity
  obtain ⟨G, hG, hGradient⟩ := exists_norm_fderiv_openPathSmoothClippedEnergyLogRatio_sq_le hB
  obtain ⟨V, hV, F, hF, hFourth⟩ := exists_openPathFlatGaussian_exp_sum_clippedFourthPower_le
    (q := r) (by norm_num [r]) (by norm_num [r])
  let K := 32 * V * C * G + (1 + F) * C * G
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro n q W T hq hW hT hTs hRad f μ D hBnd t hSmall
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let b := C * G * t ^ 2 / W
  let U (x : Fin (n + 1) → ℝ) := Real.exp (b * ∑ i, (min |x i| (2 * T)) ^ 4)
  let M : ℝ := (n + 1 : ℕ)
  let Z (x : E) := Real.exp ((1 / (2 * a)) * (Real.pi / 2 * t) ^ 2 * ‖fderiv ℝ f x‖ ^ 2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hSmall' : 4 * b * (2 * T) ^ 3 * V ≤ 1 := by
    refine (show 4 * b * (2 * T) ^ 3 * V = (32 * V * C * G) * t ^ 2 * T ^ 3 / W by unfold b; ring).le.trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)) (by positivity)) hW.le).trans hSmall
    unfold K
    exact le_add_of_nonneg_right (by positivity)
  have hU := hFourth n (mul_nonneg (by norm_num) hT.le) hb hSmall'
  have hUm : Measurable U := by unfold U; fun_prop
  have hProj : Measurable (fun x : E ↦ x.ofLp) := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurable
  have hUi : Integrable (fun x : E ↦ U x.ofLp) μ := hU.1.comp_measurable hProj
  have hDom (x : E) : Z x ≤ Real.exp (b * M) * U x.ofLp := by
    unfold Z U
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := hGradient (n := n) hq hW hT hTs hRad x
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ C * t ^ 2 by positivity)
    convert h' using 1 <;> simp only [C, b, M] <;> ring
  have hf := contDiff_openPathSmoothClippedEnergyLogRatio n q r W T
  have hZm : Measurable Z :=
    ((((hf.continuous_fderiv (by norm_num)).norm.pow 2).const_smul
      ((1 / (2 * a)) * (Real.pi / 2 * t) ^ 2)).measurable.exp)
  have hDomI := hUi.const_mul (Real.exp (b * M))
  have hZi : Integrable Z μ := hDomI.mono' hZm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hDom x)
  have hμ : μ = multivariateGaussian (0 : E) (openPathFlatPrecision r n)⁻¹ := by
    unfold μ openPathFlatQuadraticIncrementLaw
    rw [inv_one, one_smul]
  have hMean : μ[id] = 0 := by rw [hμ]; exact integral_id_multivariateGaussian'
  let _ : IsGaussian μ := hμ ▸ inferInstance
  have hPi := integral_exp_centered_gaussian_le_integral_exp_fderiv_sq hMean hf hBnd
    (openPathFlatGaussian_exp_dual_le (q := r) (by norm_num [r]) (by norm_num [r]) n) t hZi
  refine hPi.trans ((integral_mono hZi hDomI hDom).trans ?_)
  rw [integral_const_mul, ← integral_map hProj.aemeasurable hUm.aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left hU.2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (show (1 + F) * C * G ≤ K by unfold K; exact le_add_of_nonneg_left (by positivity))
    (show 0 ≤ t ^ 2 * (M / W) by unfold M; positivity)
  convert h using 1 <;> simp only [b, M] <;> ring

end NHBandPoisson
