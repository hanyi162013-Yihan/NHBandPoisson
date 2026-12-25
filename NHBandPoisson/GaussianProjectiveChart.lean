module

public import NHBandPoisson.ComplexCoordinateScaling
public import NHBandPoisson.DiagonalDensity
public import NHBandPoisson.GaussianPinnedRowSplit

/-! Density of an isotropic Gaussian line in a coordinate chart. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def gaussianProjectiveCoordinate (i : I) (v : I → ℂ) (j : RowOffPin i) : ℂ :=
  v j.val / v i

omit [Fintype I] [DecidableEq I] in
@[fun_prop] theorem measurable_gaussianProjectiveCoordinate (i : I) :
    Measurable (gaussianProjectiveCoordinate i) := by
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply j.val).div (measurable_pi_apply i)

theorem circularGaussianDensity_half (z : ℂ) :
    circularGaussianDensity (1/2) z = ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖^2)) := by
  rw [circularGaussianDensity_eq_radial (by norm_num : (0 : ℝ≥0) < 1/2)]
  push_cast
  congr 1
  norm_num
  ring

noncomputable def projectiveRadialIntegral (k : ℕ) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : ℂ, ENNReal.ofReal ((‖r‖^2)^k * Real.exp (-(D * ‖r‖^2)))

theorem projectiveRadialIntegral_scale (k : ℕ) {D : ℝ} (hD : 0 < D) :
    projectiveRadialIntegral k D =
      ENNReal.ofReal (D⁻¹^(k+1)) * projectiveRadialIntegral k 1 := by
  let c := Real.sqrt D
  let f (r : ℂ) := ENNReal.ofReal ((‖r‖^2)^k * Real.exp (-‖r‖^2))
  have hc : 0 < c := Real.sqrt_pos.mpr hD
  have hc₂ : c^2 = D := Real.sq_sqrt hD.le
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable (fun r : ℂ ↦ c • r) := measurable_const_smul _
  have hp (r : ℂ) : f (c • r) =
      ENNReal.ofReal (D^k) * ENNReal.ofReal ((‖r‖^2)^k * Real.exp (-(D * ‖r‖^2))) := by
    unfold f
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, hc₂, mul_pow,
      ← ENNReal.ofReal_mul (pow_nonneg hD.le _)]
    congr 1
    ring
  have h : (∫⁻ r : ℂ, f (c • r)) = ENNReal.ofReal D⁻¹ * projectiveRadialIntegral k 1 := by
    rw [← lintegral_map hf hm, map_addHaar_smul volume hc.ne', Complex.finrank_real_complex,
      hc₂, abs_inv, abs_of_pos hD, lintegral_smul_measure, smul_eq_mul]
    simp [projectiveRadialIntegral, f]
  have hDk : 0 < D^k := pow_pos hD _
  simp_rw [hp] at h
  rw [lintegral_const_mul _ (by fun_prop)] at h
  change ENNReal.ofReal (D^k) * projectiveRadialIntegral k D = _ at h
  calc
    _ = (ENNReal.ofReal (D^k))⁻¹ * (ENNReal.ofReal (D^k) * projectiveRadialIntegral k D) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hDk).ne' ENNReal.ofReal_ne_top,
        one_mul]
    _ = _ := by
      rw [h, ← ENNReal.ofReal_inv_of_pos hDk, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hDk.le), ← inv_pow, ← pow_succ]

/-- The chart density is the radial integral obtained by scaling the
unpinned coordinates by the pinned Gaussian coordinate. -/
theorem lintegral_gaussianProjectiveCoordinate_radial (i : I)
    {H : (RowOffPin i → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v, H (gaussianProjectiveCoordinate i v) ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2))) =
      ENNReal.ofReal ((Real.pi⁻¹)^(Fintype.card (RowOffPin i)+1)) *
      ∫⁻ x, projectiveRadialIntegral (Fintype.card (RowOffPin i)) (1 + ∑ j, ‖x j‖^2) * H x := by
  let J := RowOffPin i
  let k := Fintype.card J
  let p : ℝ≥0∞ := ENNReal.ofReal ((Real.pi⁻¹)^(k+1))
  let G (r : ℂ) (y : J → ℂ) :=
    ENNReal.ofReal (Real.exp (-(‖r‖^2 + ∑ j, ‖y j‖^2))) * H (fun j ↦ y j / r)
  let F (r : ℂ) (x : J → ℂ) :=
    ENNReal.ofReal ((‖r‖^2)^k * Real.exp (-((1+∑ j, ‖x j‖^2) * ‖r‖^2))) * H x
  have hG : Measurable (fun q : ℂ × (J → ℂ) ↦ G q.1 q.2) := by
    apply Measurable.mul (by fun_prop)
    exact hH.comp (measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_snd).div measurable_fst)
  have hF : Measurable (fun q : ℂ × (J → ℂ) ↦ F q.1 q.2) := by
    exact Measurable.mul (by fun_prop) (hH.comp measurable_snd)
  have hH' : Measurable (fun v ↦ H (gaussianProjectiveCoordinate i v)) :=
    hH.comp (measurable_gaussianProjectiveCoordinate i)
  have hIns (q : (J → ℂ) × ℂ) :
      gaussianProjectiveCoordinate i (insertPinnedRow i q) = fun j ↦ q.1 j / q.2 := by
    funext j
    simp [gaussianProjectiveCoordinate, insertPinnedRow, j.property]
  have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hdens (q : (J → ℂ) × ℂ) :
      (∏ j, circularGaussianDensity (1/2) (q.1 j)) * circularGaussianDensity (1/2) q.2 =
        p * ENNReal.ofReal (Real.exp (-(‖q.2‖^2 + ∑ j, ‖q.1 j‖^2))) := by
    simp_rw [circularGaussianDensity_half]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg hπ (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ mul_nonneg hπ (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (pow_nonneg hπ _)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Finset.sum_neg_distrib, show (Real.pi⁻¹)^(k+1) = (Real.pi⁻¹)^k*Real.pi⁻¹ from pow_succ _ _]
    rw [show -(‖q.2‖^2 + ∑ j, ‖q.1 j‖^2) = -(∑ j, ‖q.1 j‖^2) + -‖q.2‖^2 by ring, Real.exp_add]
    ring
  have hmD : Measurable (fun y : J → ℂ ↦ ∏ j, circularGaussianDensity (1/2) (y j)) := by
    exact Finset.measurable_fun_prod _ fun j _ ↦
      (measurable_circularGaussianDensity _).comp (measurable_pi_apply j)
  have hbase : (Measure.pi (fun _ : J ↦ circularGaussian (1/2))) =
      volume.withDensity (fun y : J → ℂ ↦ ∏ j, circularGaussianDensity (1/2) (y j)) := by
    have hσ : (1/2 : ℝ≥0) ≠ 0 := by norm_num
    have hfin (j : J) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (circularGaussianDensity (1/2))) := by
      rw [← circularGaussian_eq_withDensity hσ]
      infer_instance
    simp_rw [circularGaussian_eq_withDensity hσ]
    exact pi_eq_withDensity_prod (fun _ : J ↦ circularGaussianDensity (1/2))
      (fun _ ↦ measurable_circularGaussianDensity _) hfin
  have hKD : Measurable (fun q : (J → ℂ) × ℂ ↦
      (∏ j, circularGaussianDensity (1/2) (q.1 j)) * circularGaussianDensity (1/2) q.2) :=
    (hmD.comp measurable_fst).mul ((measurable_circularGaussianDensity _).comp measurable_snd)
  have hHI : Measurable (fun q : (J → ℂ) × ℂ ↦ H (gaussianProjectiveCoordinate i (insertPinnedRow i q))) :=
    hH'.comp (continuous_insertPinnedRow i).measurable
  rw [← map_prod_insertPinnedRow (1/2) i, lintegral_map hH'
    (continuous_insertPinnedRow i).measurable, hbase,
    circularGaussian_eq_withDensity (by norm_num : (1/2 : ℝ≥0) ≠ 0),
    prod_withDensity hmD (measurable_circularGaussianDensity _),
    lintegral_withDensity_eq_lintegral_mul _ hKD hHI]
  simp only [hIns, hdens]
  change (∫⁻ q : (J → ℂ) × ℂ, (p * ENNReal.ofReal (Real.exp (-(‖q.2‖^2 + ∑ j, ‖q.1 j‖^2)))) *
    H (fun j ↦ q.1 j / q.2) ∂volume.prod volume) = _
  simp_rw [mul_assoc]
  change (∫⁻ q : (J → ℂ) × ℂ, p * G q.2 q.1 ∂volume.prod volume) = _
  have hG' : Measurable (fun q : (J → ℂ) × ℂ ↦ G q.2 q.1) := by
    change Measurable ((fun q : ℂ × (J → ℂ) ↦ G q.1 q.2) ∘ Prod.swap)
    exact hG.comp measurable_swap
  rw [lintegral_const_mul _ hG', lintegral_prod_symm' _ hG']
  apply congrArg (fun t : ℝ≥0∞ ↦ p * t)
  have hinner : ∀ᵐ r : ℂ, (∫⁻ y, G r y) = ∫⁻ x, F r x := by
    have hne : ∀ᵐ r ∂(volume : Measure ℂ), r ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hr
    have hm : Measurable (G r) := by
      change Measurable ((fun q : ℂ × (J → ℂ) ↦ G q.1 q.2) ∘ (fun y : J → ℂ ↦ (r,y)))
      exact hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_complexCoordinateScale r hr hm]
    have hm' : Measurable (fun x : J → ℂ ↦ G r (r • x)) := by
      change Measurable (G r ∘ fun x : J → ℂ ↦ r • x)
      exact hm.comp (measurable_const_smul r)
    rw [← lintegral_const_mul _ hm']
    apply lintegral_congr
    intro x
    unfold G F
    have hq : (fun j ↦ (r • x) j / r) = x := by
      funext j
      change r * x j / r = x j
      field_simp
    rw [hq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    dsimp only [k]
    ring
  rw [lintegral_congr_ae hinner, lintegral_lintegral_swap (f := F) hF.aemeasurable]
  apply lintegral_congr
  intro x
  unfold F projectiveRadialIntegral
  rw [lintegral_mul_const _ (by fun_prop)]

noncomputable def gaussianProjectiveChartConstant (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi⁻¹)^(k+1)) * projectiveRadialIntegral k 1

/-- Relative to complex Lebesgue measure on the free coordinates, an
isotropic Gaussian line has density proportional to the reciprocal of
its pinned squared length to the power of the full dimension. -/
theorem lintegral_gaussianProjectiveCoordinate (i : I)
    {H : (RowOffPin i → ℂ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v, H (gaussianProjectiveCoordinate i v) ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2))) =
      gaussianProjectiveChartConstant (Fintype.card (RowOffPin i)) *
      ∫⁻ x, ENNReal.ofReal ((1 + ∑ j, ‖x j‖^2)⁻¹^(Fintype.card (RowOffPin i)+1)) * H x := by
  let J := RowOffPin i
  let k := Fintype.card J
  let f (x : J → ℂ) := ENNReal.ofReal ((1 + ∑ j, ‖x j‖^2)⁻¹^(k+1)) * H x
  have hm : Measurable f := (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hH
  rw [lintegral_gaussianProjectiveCoordinate_radial i hH]
  have h (x : J → ℂ) : projectiveRadialIntegral k (1 + ∑ j, ‖x j‖^2) * H x =
      projectiveRadialIntegral k 1 * f x := by
    rw [projectiveRadialIntegral_scale k (by positivity)]
    unfold f
    ring
  change ENNReal.ofReal ((Real.pi⁻¹)^(k+1)) *
    (∫⁻ x : J → ℂ, projectiveRadialIntegral k (1 + ∑ j, ‖x j‖^2) * H x) = _
  simp_rw [h]
  rw [lintegral_const_mul _ hm]
  exact (mul_assoc _ _ _).symm

theorem gaussianProjectiveChartConstant_ne_zero (k : ℕ) : gaussianProjectiveChartConstant k ≠ 0 := by
  let i : Fin (k+1) := 0
  have hcard : Fintype.card (RowOffPin i) = k := by
    simp [RowOffPin, Fintype.card_subtype_compl, Fintype.card_fin]
  have h := lintegral_gaussianProjectiveCoordinate i (H := fun _ ↦ 1) measurable_const
  rw [hcard, lintegral_const, measure_univ, mul_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact one_ne_zero h

theorem gaussianProjectiveChartConstant_ne_top (k : ℕ) : gaussianProjectiveChartConstant k ≠ ∞ := by
  let i : Fin (k+1) := 0
  have hcard : Fintype.card (RowOffPin i) = k := by
    simp [RowOffPin, Fintype.card_subtype_compl, Fintype.card_fin]
  have h := lintegral_gaussianProjectiveCoordinate i (H := fun _ ↦ 1) measurable_const
  rw [hcard, lintegral_const, measure_univ, mul_one] at h
  intro hz
  rw [hz] at h
  simp only [mul_one] at h
  let Z := ∫⁻ x : RowOffPin i → ℂ, ENNReal.ofReal ((1 + ∑ j, ‖x j‖^2)⁻¹^(k+1))
  change (1 : ℝ≥0∞) = ∞ * Z at h
  by_cases h0 : Z = 0
  · rw [h0, mul_zero] at h
    exact one_ne_zero h
  · rw [ENNReal.top_mul h0] at h
    exact ENNReal.one_ne_top h

end NHBandPoisson
