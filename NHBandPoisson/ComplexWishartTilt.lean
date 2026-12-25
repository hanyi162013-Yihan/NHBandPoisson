module

public import NHBandPoisson.ComplexWishartDeterminantMoments

/-! Tilting the square complex Wishart law by a determinant power adds Gaussian rows. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem lintegral_gammaNatShape_tilt (n p : ℕ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ r, ENNReal.ofReal (r^p)*f r ∂gammaMeasure (n+1) 1) =
      ((n+p).factorial : ℝ≥0∞) / (n.factorial : ℝ≥0∞) *
        ∫⁻ r, f r ∂gammaMeasure ((n+p:ℕ)+1) 1 := by
  let C := ((n+p).factorial : ℝ≥0∞)
  let D := (n.factorial : ℝ≥0∞)
  have hC₀ : C ≠ 0 := by dsimp [C]; exact_mod_cast Nat.factorial_ne_zero (n+p)
  have hC₁ : C ≠ ⊤ := ENNReal.natCast_ne_top _
  have hGamma (x : ℝ) : Measurable (gammaPDF x 1) :=
    (measurable_gammaPDFReal x 1).ennreal_ofReal
  have hPow : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r^p)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hF : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r^p)*f r) := hPow.mul hf
  simp only [gammaMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (hGamma _) hF,
    lintegral_withDensity_eq_lintegral_mul _ (hGamma _) hf]
  rw [← lintegral_const_mul' _ _ (ENNReal.div_ne_top hC₁ (by
    exact_mod_cast Nat.factorial_ne_zero n))]
  apply lintegral_congr
  intro r
  change gammaPDF (n+1) 1 r * (ENNReal.ofReal (r^p)*f r) =
    (C / D) * (gammaPDF ((n+p:ℕ)+1) 1 r*f r)
  rw [← mul_assoc,← mul_assoc]
  congr 1
  by_cases hr : 0 ≤ r
  · have hE : ENNReal.ofReal (r^n * Real.exp (-r)) * ENNReal.ofReal (r^p) =
        ENNReal.ofReal (r^(n+p) * Real.exp (-r)) := by
      rw [← ENNReal.ofReal_mul (by positivity),pow_add]
      congr 1
      ring
    rw [gammaPDF_natShape_one hr,gammaPDF_natShape_one hr,mul_assoc,hE]
    let e := ENNReal.ofReal (r^(n+p) * Real.exp (-r))
    change D⁻¹ * e = (C/D) * (C⁻¹ * e)
    rw [div_eq_mul_inv]
    calc
      _ = (C * C⁻¹) * (D⁻¹ * e) := by rw [ENNReal.mul_inv_cancel hC₀ hC₁,one_mul]
      _ = _ := by ac_rfl
  · rw [gammaPDF_of_neg (lt_of_not_ge hr),gammaPDF_of_neg (lt_of_not_ge hr),zero_mul,mul_zero]

private theorem measurable_complexWishartDetPower (k p : ℕ) :
    Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ ENNReal.ofReal (A.det.re^p)) :=
  ((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal

/-- The normalized determinant tilt of the square Gram law is the law of a taller Gaussian Gram. -/
theorem lintegral_complexWishartLaw_square_det_tilt (k p : ℕ)
    {f : Matrix (Fin k) (Fin k) ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) * f A ∂complexWishartLaw k k) =
      (∏ j ∈ Finset.range k, ((j+p).factorial : ℝ≥0∞) / (j.factorial : ℝ≥0∞)) *
        ∫⁻ A, f A ∂complexWishartLaw (k+p) k := by
  induction k with
  | zero =>
    have h (A : Matrix (Fin 0) (Fin 0) ℂ) : ENNReal.ofReal (A.det.re^p) = 1 := by
      rw [Matrix.det_isEmpty]
      simp
    have hF (A : Matrix (Fin 0) (Fin 0) ℂ) : f A = f 0 :=
      congrArg f (Subsingleton.elim A 0)
    simp only [h,hF,one_mul,lintegral_const,measure_univ,mul_one,Finset.range_zero,Finset.prod_empty]
  | succ k ih =>
    let X (r : ℝ) (z : Fin k → ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :=
      f (complexWishartSchurExtension r z B)
    let ν := Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))
    let M := ∏ j ∈ Finset.range k, ((j+p).factorial : ℝ≥0∞) / (j.factorial : ℝ≥0∞)
    let g (r : ℝ) := ∫⁻ z, ∫⁻ B, X r z B ∂complexWishartLaw (k+p) k ∂ν
    have hM : M ≠ ⊤ := ENNReal.prod_ne_top (fun j _ ↦ ENNReal.div_ne_top
      (ENNReal.natCast_ne_top _) (by exact_mod_cast Nat.factorial_ne_zero j))
    have hX : Measurable (fun x : ℝ × ((Fin k → ℂ) × Matrix (Fin k) (Fin k) ℂ) ↦ X x.1 x.2.1 x.2.2) :=
      hf.comp (continuous_complexWishartSchurExtension k).measurable
    have hg : Measurable g := by
      apply Measurable.lintegral_prod_right
      change Measurable (fun y : ℝ × (Fin k → ℂ) ↦ ∫⁻ B, X y.1 y.2 B ∂complexWishartLaw (k+p) k)
      apply Measurable.lintegral_prod_right
      exact hX.comp (measurable_fst.comp measurable_fst |>.prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hInner (r : ℝ) (hr : 0 < r) :
        (∫⁻ z : Fin k → ℂ, ∫⁻ B,
          ENNReal.ofReal ((complexWishartSchurExtension r z B).det.re^p) * X r z B
            ∂complexWishartLaw k k ∂ν) = M * (ENNReal.ofReal (r^p)*g r) := by
      have hFact (z : Fin k → ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
          ENNReal.ofReal ((complexWishartSchurExtension r z B).det.re^p) =
            ENNReal.ofReal (r^p) * ENNReal.ofReal (B.det.re^p) := by
        rw [det_complexWishartSchurExtension r hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,mul_pow,ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      simp_rw [hFact,mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hTilt (z : Fin k → ℂ) :
          (∫⁻ B, ENNReal.ofReal (B.det.re^p)*X r z B ∂complexWishartLaw k k) =
            M * ∫⁻ B, X r z B ∂complexWishartLaw (k+p) k := by
        exact ih (hX.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      simp_rw [hTilt,lintegral_const_mul' _ _ hM]
      change ENNReal.ofReal (r^p) * (M * g r) = M * (ENNReal.ofReal (r^p) * g r)
      exact mul_left_comm _ _ _
    have hWeight : Measurable (fun A ↦ ENNReal.ofReal (A.det.re^p) * f A) :=
      (measurable_complexWishartDetPower (k+1) p).mul hf
    rw [lintegral_complexWishartLaw_schur k k hWeight]
    change (∫⁻ r, (∫⁻ z : Fin k → ℂ, ∫⁻ B,
      ENNReal.ofReal ((complexWishartSchurExtension r z B).det.re^p) * X r z B
        ∂complexWishartLaw k k ∂ν) ∂gammaMeasure (k+1) 1) = _
    rw [lintegral_congr_ae ((ae_gammaNatShape_pos k).mono hInner),lintegral_const_mul' _ _ hM,
      lintegral_gammaNatShape_tilt k p hg,Finset.prod_range_succ,← mul_assoc]
    rw [show k+1+p = k+p+1 by omega,lintegral_complexWishartLaw_schur (k+p) k hf]

end NHBandPoisson
