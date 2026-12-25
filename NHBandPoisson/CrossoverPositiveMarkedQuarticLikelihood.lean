module

public import NHBandPoisson.CrossoverPositiveRetainedLikelihood

public import NHBandPoisson.CrossoverSourcePositiveDefectRetainedQuartic

/-! A retained positive-frame sector may carry both the tapered quartic
correction and a mark with a fourth Gaussian moment. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "V[" n "," k "]" => EuclideanSpace ℝ (Fin n × K[k])

set_option maxHeartbeats 4900000 in
theorem exists_crossoverPositiveMarkedQuarticLikelihood_bound (k : ℕ) {δ c β : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (hβ : 0≤β) :
    ∃ r C W₀ : ℝ, 0 < r ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i, e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → W₀ ≤ W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin n)) (M : V[n,k] → ℝ≥0∞), Measurable M →
        ∀ {T : ℝ≥0∞},
        let A := crossoverPositiveDefectPrecision k q c D
        let μ := multivariateGaussian (0:V[n,k]) ((2*W)⁻¹ • A⁻¹)
        let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘
          ginibreEuclideanClip ε)
        let Q := crossoverSourcePositiveDefectClippedQuartic ε
        let H (x : Fin n × K[k] → ℝ) :=
          ∑ i ∈ Dᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p*x (i,p)
        (∫⁻ x, M x^4 ∂μ) ≤ T →
        (∫⁻ x : Fin n × K[k] → ℝ,
          ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+β*W*Q (toLp 2 x)))*M (toLp 2 x)) ≤
          (ENNReal.ofReal (Real.exp (C*((n:ℝ)/W+(n:ℝ)/Real.sqrt W)))*T^(1/4:ℝ)) *
            ∫⁻ x : Fin n × K[k] → ℝ,
              ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x))) := by
  let a := min (δ/9) c
  let B := 1+∑ p : K[k], |crossoverPositiveDefectHaarCharacter k p|
  have ha : 0 < a := lt_min (by positivity) hc
  have hB : 0 < B := by unfold B; positivity
  let W₀ := (max (4*B) (2/a))^2
  have hMax : 0 < max (4*B) (2/a) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hW₀ : 0 < W₀ := sq_pos_of_pos hMax
  obtain ⟨r,C₀,hr,hC₀,hTilt⟩ :=
    exists_integral_exp_crossoverSourcePositiveDefectCubicQuartic_le k hδ hδ₁ hc hc₁
      (B:=4*(β+1)) (by positivity)
  let C₁ := ((2*B)^2/2+a⁻¹)*(Fintype.card K[k]:ℝ)/2
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  let C := C₀+C₁
  refine ⟨r,C,W₀,hr,add_pos_of_pos_of_nonneg hC₀ hC₁,hW₀,?_⟩
  intro n e he q W ε hq hBulk hWidth hε hCut D I M hM T A μ F Q H hT
  let J := Fin n × K[k]
  have hW := hW₀.trans_le hWidth
  have hWidth' : max (4*B) (2/a) ≤ Real.sqrt W := by
    have h := Real.sqrt_le_sqrt hWidth
    simpa only [W₀,Real.sqrt_sq hMax.le] using h
  have hBa : 4*B ≤ Real.sqrt W := (le_max_left _ _).trans hWidth'
  have hAa : 2 ≤ a*Real.sqrt W := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hWidth')
  have hP := posDef_crossoverPositiveDefectPrecision k hq hδ hδ₁ hBulk hc hc₁ D
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ =>
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  let G (x : V[n,k]) := ENNReal.ofReal (Real.exp (-W*F x+β*W*Q x))
  let U (x : V[n,k]) := G x*M x
  have hG : Measurable G := (((hF.const_mul _).add
    ((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _)).exp).ennreal_ofReal
  have hU : Measurable U := hG.mul hM
  obtain ⟨hI,hTilt'⟩ := hTilt e he hq hBulk hW hε hCut (s:= -4) (t:=4*β)
    (by rw [abs_neg,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]; linarith only [hβ])
    (by positivity) (by linarith) D I
  have hG₄ : (∫⁻ x, G x^4 ∂μ) ≤ ENNReal.ofReal (Real.exp (C₀*(n:ℝ)/W)) := by
    have hPow (x : V[n,k]) : G x^4 =
        ENNReal.ofReal (Real.exp (((-4:ℝ)*W)*F x+(4*β)*W*Q x)) := by
      unfold G
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      push_cast
      ring
    simp_rw [hPow]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hTilt'
  let u := ENNReal.ofReal (Real.exp (C₀*(n:ℝ)/W))
  have hU₂ : (∫⁻ x, U x^2 ∂μ) ≤ u^(1/2:ℝ)*T^(1/2:ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hG.pow_const 2).aemeasurable (hM.pow_const 2).aemeasurable
    simp only [Pi.mul_apply,show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast] at h
    simp only [← pow_mul] at h
    refine (show (∫⁻ x, U x^2 ∂μ) ≤ _ from ?_).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hG₄ (by norm_num))
        (ENNReal.rpow_le_rpow hT (by norm_num)))
    simpa only [U,mul_pow,Nat.reduceMul,Nat.cast_ofNat] using h
  have hZ := lintegral_crossoverGaussianLinear_and_test_le hP hW ha
    (crossoverPositiveDefectPrecision_lower k hq hδ hδ₁ hBulk hc₁ D) hBa hAa U hU _ hU₂
  have hH (x : J → ℝ) : H x ≤ ∑ j : J, (B*|x j|+B*(x j)^2) := by
    have hC (p : K[k]) : |crossoverPositiveDefectHaarCharacter k p| ≤ B :=
      (Finset.single_le_sum (fun a _ => abs_nonneg (crossoverPositiveDefectHaarCharacter k a))
        (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    have hTerm (i : Fin n) (p : K[k]) :
        crossoverPositiveDefectHaarCharacter k p*x (i,p) ≤ B*|x (i,p)|+B*(x (i,p))^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hC p) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    unfold H
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hTerm i p).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun p _ => by positivity)
  refine (lintegral_mono (g := fun x : J → ℝ => U (toLp 2 x)*ENNReal.ofReal
    (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))) fun x => ?_).trans (hZ.trans ?_)
  · change _ ≤ (ENNReal.ofReal (Real.exp (-W*F (toLp 2 x)+β*W*Q (toLp 2 x)))*M (toLp 2 x)) *
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))
    rw [mul_right_comm (ENNReal.ofReal (Real.exp (-W*F (toLp 2 x)+β*W*Q (toLp 2 x))))
      (M (toLp 2 x)),← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hH x]))) le_rfl
  · rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    norm_num only
    unfold u
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul,
      ← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl) le_rfl
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have he : ((2*B)^2/2+a⁻¹)*((n:ℝ)*Fintype.card K[k])/(2*Real.sqrt W) =
        C₁*((n:ℝ)/Real.sqrt W) := by
      unfold C₁
      field_simp [Real.sqrt_ne_zero'.mpr hW]
    rw [he,mul_div_assoc C₀]
    have h₁ : 0 ≤ (n:ℝ)/W := by positivity
    have h₂ : 0 ≤ (n:ℝ)/Real.sqrt W := by positivity
    dsimp only [C]
    nlinarith only [mul_nonneg hC₀.le h₁,mul_nonneg hC₀.le h₂,mul_nonneg hC₁ h₁]

end NHBandPoisson
