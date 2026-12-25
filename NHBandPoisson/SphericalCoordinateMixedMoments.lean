module

public import NHBandPoisson.GaussianBlockPolarLaw
public import NHBandPoisson.SphericalShareParticipationConcentration
public import NHBandPoisson.SphereDirectionalLog
public import Mathlib.Probability.Independence.Integration

/-! Exact mixed moments of the squared coordinates of a complex
spherical direction, from independent Gaussian radius and direction. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem lintegral_gammaNatShape_pow (n k : ℕ) :
    (∫⁻ t : ℝ, ENNReal.ofReal (t ^ k) ∂gammaMeasure (n + 1) 1) =
      (((n + k).factorial : ℕ) : ℝ≥0∞) / ((n.factorial : ℕ) : ℝ≥0∞) := by
  let C := (((n + k).factorial : ℕ) : ℝ≥0∞)
  let D := ((n.factorial : ℕ) : ℝ≥0∞)
  have hC₀ : C ≠ 0 := by dsimp [C]; exact_mod_cast Nat.factorial_ne_zero (n + k)
  have hCTop : C ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMeas (s : ℝ) : Measurable (gammaPDF s 1) := ENNReal.measurable_ofReal.comp
    (measurable_gammaPDFReal s 1)
  have hF : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ k)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume (hMeas (n + 1)) hF]
  have hEq (t : ℝ) :
      gammaPDF (n + 1) 1 t * ENNReal.ofReal (t ^ k) = (C / D) * gammaPDF ((n + k : ℕ) + 1 : ℝ) 1 t := by
    by_cases ht : 0 ≤ t
    · rw [gammaPDF_natShape_one ht, gammaPDF_natShape_one ht, ← mul_assoc]
      have hPow : ENNReal.ofReal (t ^ n * Real.exp (-t)) * ENNReal.ofReal (t ^ k) =
          ENNReal.ofReal (t ^ (n + k) * Real.exp (-t)) := by
        rw [← ENNReal.ofReal_mul (by positivity), pow_add]
        congr 1
        ring
      change D⁻¹ * ENNReal.ofReal (t ^ n * Real.exp (-t)) * ENNReal.ofReal (t ^ k) =
        C / D * C⁻¹ * ENNReal.ofReal (t ^ (n + k) * Real.exp (-t))
      rw [mul_assoc, hPow, div_eq_mul_inv, mul_right_comm C, ENNReal.mul_inv_cancel hC₀ hCTop, one_mul]
    · rw [gammaPDF_of_neg (lt_of_not_ge ht), gammaPDF_of_neg (lt_of_not_ge ht), zero_mul, mul_zero]
  change (∫⁻ t, gammaPDF (n + 1) 1 t * ENNReal.ofReal (t ^ k)) = C / D
  simp_rw [hEq]
  have hShape : 0 < ((n + k : ℕ) + 1 : ℝ) := by positivity
  rw [lintegral_const_mul _ (hMeas _), lintegral_gammaPDF_eq_one hShape zero_lt_one, mul_one]

theorem lintegral_standardGaussianPi_coordinate_power_prod {I : Type*} [Fintype I] (a : I → ℕ) :
    (∫⁻ x : I → ℂ, ∏ j, ENNReal.ofReal ((‖x j‖ ^ 2) ^ a j)
      ∂Measure.pi (fun _ : I ↦ circularGaussian (1 / 2))) =
      ∏ j, ((a j).factorial : ℝ≥0∞) := by
  let μ := circularGaussian (1 / 2)
  let f (j : I) (z : ℂ) := ENNReal.ofReal ((‖z‖ ^ 2) ^ a j)
  have hf (j : I) : Measurable (f j) := ENNReal.measurable_ofReal.comp (((continuous_norm.pow 2).pow _).measurable)
  have hI : iIndepFun (fun j (x : I → ℂ) ↦ f j (x j)) (Measure.pi fun _ : I ↦ μ) :=
    iIndepFun_pi (fun j ↦ (hf j).aemeasurable)
  change (∫⁻ x, ∏ j, f j (x j) ∂Measure.pi (fun _ : I ↦ μ)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hI
    (fun j ↦ (hf j).comp (measurable_pi_apply j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [(measurePreserving_eval (fun _ : I ↦ μ) j).lintegral_comp (hf j)]
  have hG : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ a j)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (t ^ a j) ∂μ.map (fun z : ℂ ↦ ‖z‖ ^ 2) :=
      (lintegral_map hG (continuous_norm.pow 2).measurable).symm
    _ = _ := by
      have h := circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)
      change (circularGaussian (1 / 2)).map (fun z : ℂ ↦ ‖z‖ ^ 2) = _ at h
      rw [show μ.map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 from by simpa [μ] using h]
      exact lintegral_unitExp_pow (a j)

set_option maxHeartbeats 1250000 in
theorem lintegral_sphericalCoordinateShareLaw_mixedMoment (n : ℕ) (a : Fin (n + 1) → ℕ) :
    (∫⁻ u, ∏ j, ENNReal.ofReal ((u j) ^ a j) ∂sphericalCoordinateShareLaw (n + 1)) =
      (∏ j, ((a j).factorial : ℝ≥0∞)) *
        ((n.factorial : ℝ≥0∞) / ((n + ∑ j, a j).factorial : ℝ≥0∞)) := by
  let I := Fin (n + 1)
  let μ := Measure.pi fun _ : I ↦ circularGaussian (1 / 2)
  let K := ∑ j, a j
  let F (u : I → ℝ) := ∏ j, ENNReal.ofReal (u j ^ a j)
  let G (v : I → ℂ) := F (squaredDirectionShares v)
  let H (r : ℝ) := ENNReal.ofReal (r ^ K)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun j _ ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).pow_const _)
  have hG : Measurable G := hF.comp measurable_squaredDirectionShares
  have hH : Measurable H := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hR : ∀ᵐ v ∂μ, 0 < directionLengthSq v := by
    let j : I := 0
    filter_upwards [ae_circularGaussianPi_coordinate_ne_zero j (σ := 1 / 2) (by norm_num)] with v hv
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)).trans_le
      (Finset.single_le_sum (f := fun i : I ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hPoint : ∀ᵐ v ∂μ, G (normalizedGaussianDirection v) * H (directionLengthSq v) =
      ∏ j, ENNReal.ofReal ((‖v j‖ ^ 2) ^ a j) := by
    filter_upwards [hR] with v hv
    let r := directionLengthSq v
    have hRad : H r = ∏ j, ENNReal.ofReal (r ^ a j) := by
      change ENNReal.ofReal (r ^ (∑ j, a j)) = _
      rw [← Finset.prod_pow_eq_pow_sum]
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg hv.le _)]
    change F (squaredDirectionShares (normalizedGaussianDirection v)) * H r = _
    rw [hRad]
    dsimp [F]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [squaredDirectionShares_normalizedGaussianDirection,
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg (sq_nonneg _) hv.le) _),
      ← mul_pow, div_mul_cancel₀ _ hv.ne']
  have hProd := lintegral_standardGaussianDirection_mass_product hG hH
  change (∫⁻ v, G (normalizedGaussianDirection v) * H (directionLengthSq v) ∂μ) =
    (∫⁻ v, G (normalizedGaussianDirection v) ∂μ) * (∫⁻ v, H (directionLengthSq v) ∂μ) at hProd
  have hDir : (∫⁻ v, G (normalizedGaussianDirection v) ∂μ) =
      ∫⁻ u, F u ∂sphericalCoordinateShareLaw (n + 1) := by
    rw [sphericalCoordinateShareLaw, kernelSphereLaw,
      lintegral_map hF measurable_squaredDirectionShares, lintegral_map hG measurable_normalizedGaussianDirection]
  rw [lintegral_congr_ae hPoint, lintegral_standardGaussianPi_coordinate_power_prod,
    hDir, lintegral_standardGaussianBlockMass _ hH, lintegral_gammaNatShape_pow] at hProd
  let A := ((n + K).factorial : ℝ≥0∞)
  let B := (n.factorial : ℝ≥0∞)
  have hA₀ : A ≠ 0 := by dsimp [A]; exact_mod_cast Nat.factorial_ne_zero (n + K)
  have hB₀ : B ≠ 0 := by dsimp [B]; exact_mod_cast Nat.factorial_ne_zero n
  have hATop : A ≠ ⊤ := ENNReal.natCast_ne_top _
  have hBTop : B ≠ ⊤ := ENNReal.natCast_ne_top _
  have hInv : (A / B) * (B / A) = 1 := by
    simp only [div_eq_mul_inv]
    calc
      _ = (A * A⁻¹) * (B * B⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hA₀ hATop, ENNReal.mul_inv_cancel hB₀ hBTop, one_mul]
  change (∫⁻ u, F u ∂sphericalCoordinateShareLaw (n + 1)) = (∏ j, ((a j).factorial : ℝ≥0∞)) * (B / A)
  calc
    _ = ((∫⁻ u, F u ∂sphericalCoordinateShareLaw (n + 1)) * (A / B)) * (B / A) := by
      rw [mul_assoc, hInv, mul_one]
    _ = _ := by rw [← hProd]

theorem integrable_sphericalCoordinateShareLaw_mixedMoment (n : ℕ) (a : Fin (n + 1) → ℕ) :
    Integrable (fun u ↦ ∏ j, (u j) ^ a j) (sphericalCoordinateShareLaw (n + 1)) := by
  apply Integrable.of_bound (Finset.measurable_fun_prod _ fun j _ ↦
    (measurable_pi_apply j).pow_const _).aestronglyMeasurable 1
  filter_upwards [ae_all_iff.mpr (fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j)] with u hu
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun j _ ↦ pow_nonneg (hu j).1 _))]
  exact Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hu j).1 _) (fun j _ ↦ pow_le_one₀ (hu j).1 (hu j).2)

theorem integral_sphericalCoordinateShareLaw_mixedMoment (n : ℕ) (a : Fin (n + 1) → ℕ) :
    (∫ u, (∏ j, (u j) ^ a j) ∂sphericalCoordinateShareLaw (n + 1)) =
      (∏ j, ((a j).factorial : ℝ)) *
        ((n.factorial : ℝ) / ((n + ∑ j, a j).factorial : ℝ)) := by
  have hPow : ∀ᵐ u ∂sphericalCoordinateShareLaw (n + 1), ∀ j, 0 ≤ (u j) ^ a j := by
    filter_upwards [ae_all_iff.mpr (fun j : Fin (n + 1) ↦ ae_sphericalCoordinateShareLaw_mem_unitInterval j)] with u hu
    exact fun j ↦ pow_nonneg (hu j).1 _
  have hNN : ∀ᵐ u ∂sphericalCoordinateShareLaw (n + 1), 0 ≤ ∏ j, (u j) ^ a j :=
    hPow.mono (fun _ hu ↦ Finset.prod_nonneg (fun j _ ↦ hu j))
  have hEq : ∀ᵐ u ∂sphericalCoordinateShareLaw (n + 1),
      ENNReal.ofReal (∏ j, (u j) ^ a j) = ∏ j, ENNReal.ofReal ((u j) ^ a j) :=
    hPow.mono fun u hu ↦ ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hu j)
  have h := lintegral_sphericalCoordinateShareLaw_mixedMoment n a
  rw [← lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_sphericalCoordinateShareLaw_mixedMoment n a) hNN] at h
  have hReal := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNN), ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hReal

theorem prod_coordinate_ite_pow {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (i : I) (k : ℕ) :
    (∏ j, u j ^ (if j = i then k else 0)) = u i ^ k := by
  calc
    _ = ∏ j, (if j = i then u j ^ k else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := Fintype.prod_ite_eq' i (fun j ↦ u j ^ k)

theorem integral_sphericalCoordinateShareLaw_pow (n k : ℕ) (i : Fin (n + 1)) :
    (∫ u, (u i) ^ k ∂sphericalCoordinateShareLaw (n + 1)) =
      (k.factorial : ℝ) * ((n.factorial : ℝ) / ((n + k).factorial : ℝ)) := by
  let a (j : Fin (n + 1)) := if j = i then k else 0
  have hSum : (∑ j, a j) = k := by simp only [a, Fintype.sum_ite_eq']
  have hProd : (∏ j, ((a j).factorial : ℝ)) = (k.factorial : ℝ) := by
    simp only [a, apply_ite Nat.factorial, apply_ite (Nat.cast : ℕ → ℝ), Nat.factorial_zero, Nat.cast_one,
      Fintype.prod_ite_eq']
  have hPoint (u : Fin (n + 1) → ℝ) : (∏ j, (u j) ^ a j) = (u i) ^ k := by
    exact prod_coordinate_ite_pow u i k
  have h := integral_sphericalCoordinateShareLaw_mixedMoment n a
  simpa only [hPoint, hSum, hProd] using h

theorem integral_sphericalCoordinateShareLaw_pow_mul_pow (n k l : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    (∫ u, (u i) ^ k * (u j) ^ l ∂sphericalCoordinateShareLaw (n + 1)) =
      ((k.factorial : ℝ) * (l.factorial : ℝ)) *
        ((n.factorial : ℝ) / ((n + (k + l)).factorial : ℝ)) := by
  let a (q : Fin (n + 1)) := (if q = i then k else 0) + (if q = j then l else 0)
  have hSum : (∑ q, a q) = k + l := by simp only [a, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  have hFn (q : Fin (n + 1)) : (a q).factorial =
      (if q = i then k.factorial else 1) * (if q = j then l.factorial else 1) := by
    by_cases hi : q = i
    · subst q
      simp [a, hij]
    · by_cases hj : q = j
      · subst q
        simp [a, hij.symm]
      · simp [a, hi, hj]
  have hProd : (∏ q, ((a q).factorial : ℝ)) = (k.factorial : ℝ) * (l.factorial : ℝ) := by
    simp_rw [hFn, Nat.cast_mul, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one,
      Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hPoint (u : Fin (n + 1) → ℝ) : (∏ q, (u q) ^ a q) = (u i) ^ k * (u j) ^ l := by
    simp only [a, pow_add, Finset.prod_mul_distrib, prod_coordinate_ite_pow]
  have h := integral_sphericalCoordinateShareLaw_mixedMoment n a
  simpa only [hPoint, hSum, hProd] using h

end NHBandPoisson
