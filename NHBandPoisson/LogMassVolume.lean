module

public import NHBandPoisson.BlockMassVolume

/-! Radial integration after dividing by the constraint mass powers. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- The measure dμ/μ on positive masses. -/
noncomputable def positiveMassHaar : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity (fun t ↦ (ENNReal.ofReal t)⁻¹)

theorem lintegral_logMassRatio (m : ℝ) (hm : 0 < m) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioi (0 : ℝ), (ENNReal.ofReal t)⁻¹ * F (Real.log t - Real.log m)) =
      ∫⁻ x : ℝ, F x := by
  let f (x : ℝ) := m * Real.exp x
  let D (x : ℝ) : ℝ →L[ℝ] ℝ := f x • ContinuousLinearMap.id ℝ ℝ
  have hD (x : ℝ) : HasFDerivAt f (D x) x := by
    have h := ((Real.hasDerivAt_exp x).const_mul m).hasFDerivAt
    convert h using 1
    apply ContinuousLinearMap.ext
    intro t
    change f x * t = t * f x
    exact mul_comm _ _
  have hf : Set.InjOn f Set.univ := by
    intro x _ y _ h
    exact Real.exp_injective (mul_left_cancel₀ hm.ne' h)
  have hs : f '' Set.univ = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, _, rfl⟩
      exact mul_pos hm (Real.exp_pos _)
    · intro ht
      have ht₀ : 0 < t := ht
      refine ⟨Real.log (t / m), Set.mem_univ _, ?_⟩
      unfold f
      rw [Real.exp_log (div_pos ht₀ hm)]
      field_simp
  have hdet (x : ℝ) : (D x).det = f x := by
    change LinearMap.det (f x • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  let G (t : ℝ) := (ENNReal.ofReal t)⁻¹ * F (Real.log t - Real.log m)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℝ)
    MeasurableSet.univ (fun x _ ↦ (hD x).hasFDerivWithinAt) hf G
  rw [hs, Measure.restrict_univ] at h
  rw [h]
  apply lintegral_congr
  intro x
  have hpos : 0 < f x := mul_pos hm (Real.exp_pos _)
  have hlog : Real.log (f x) - Real.log m = x := by
    unfold f
    rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  dsimp only [G]
  rw [hdet, abs_of_pos hpos, hlog, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [hpos]) ENNReal.ofReal_ne_top, one_mul]

theorem map_positiveMassHaar_logRatio (m : ℝ) (hm : 0 < m) :
    positiveMassHaar.map (fun t ↦ Real.log t - Real.log m) = volume := by
  ext S hS
  let F : ℝ → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hlog : Measurable (fun t : ℝ ↦ Real.log t - Real.log m) :=
    Real.measurable_log.sub_const _
  have hP : Measurable (fun t : ℝ ↦ (ENNReal.ofReal t)⁻¹) := ENNReal.measurable_ofReal.inv
  have hFl (ν : Measure ℝ) : (∫⁻ t, F t ∂ν) = ν S := by
    simp only [F, lintegral_indicator_const hS, one_mul]
  rw [← hFl (positiveMassHaar.map _), ← hFl (volume : Measure ℝ), lintegral_map hF hlog,
    positiveMassHaar]
  have hFG : Measurable (fun t : ℝ ↦ F (Real.log t - Real.log m)) := hF.comp hlog
  rw [lintegral_withDensity_eq_lintegral_mul _ hP hFG]
  exact lintegral_logMassRatio m hm F

/-- The pinned block contributes a finite constant after integrating its
radial mass. The chart has (n+1) free complex coordinates in that block. -/
theorem lintegral_pinnedMassFactor (n : ℕ) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ n / (1 + t) ^ (n + 2))) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let f (x : ℝ) := x / (1 - x)
  let D (x : ℝ) : ℝ →L[ℝ] ℝ := ((1 - x) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hD {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasFDerivAt f (D x) x := by
    have hn : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hd := (hasDerivAt_id' x).div ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)) hn
    change HasDerivAt f ((1 * (1 - x) - x * (0 - 1)) / (1 - x) ^ 2) x at hd
    have he : (1 * (1 - x) - x * (0 - 1)) / (1 - x) ^ 2 = ((1 - x) ^ 2)⁻¹ := by
      field_simp
      ring
    rw [he] at hd
    convert hd.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro y
    change ((1 - x) ^ 2)⁻¹ * y = y * ((1 - x) ^ 2)⁻¹
    exact mul_comm _ _
  have hf : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy he
    have hh : x * (1 - y) = y * (1 - x) :=
      (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne').1 he
    linarith only [hh, show x * y = y * x by ring]
  have hs : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hx.1 (sub_pos.mpr hx.2)
    · intro ht
      have ht₀ : 0 < t := ht
      have hd : 0 < 1 + t := by positivity
      refine ⟨t / (1 + t), ⟨div_pos ht₀ hd, (div_lt_iff₀ hd).2 (by linarith)⟩, ?_⟩
      dsimp [f]
      have he : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
      rw [he, div_inv_eq_mul, div_mul_cancel₀ _ hd.ne']
  have hdet (x : ℝ) : (D x).det = ((1 - x) ^ 2)⁻¹ := by
    change LinearMap.det (((1 - x) ^ 2)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  let G (t : ℝ) := ENNReal.ofReal (t ^ n / (1 + t) ^ (n + 2))
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℝ)
    measurableSet_Ioo (fun _ hx ↦ (hD hx).hasFDerivWithinAt) hf G
  rw [hs] at h
  change (∫⁻ t in Set.Ioi (0 : ℝ), G t) = _
  rw [h]
  have hcalc : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |(D x).det| * G (f x)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ n) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp only [G]
    rw [hdet, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold f
    have he : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
    rw [he, div_pow, inv_pow]
    field_simp
    ring
  rw [hcalc, lintegral_Ioo_pow n zero_lt_one, one_pow, ENNReal.ofReal_one, one_mul]

end NHBandPoisson
