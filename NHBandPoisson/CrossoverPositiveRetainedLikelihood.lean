module

public import NHBandPoisson.CrossoverPositiveDefectGaussian
public import NHBandPoisson.CrossoverPositiveLikelihoodReadout
public import NHBandPoisson.CrossoverScalarWeightedGaussian

/-! On the retained edges the cubic remainder and the triangular Haar
character share the Gaussian of the completed defect precision. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

theorem measurable_crossoverPositivePairCoordinateRemainder (q : ℝ) :
    Measurable (crossoverPositivePairCoordinateRemainder (k := k) q) := by
  let g := ginibreFrameTriangular (k := k+1)
  let A := ginibreFramePairLeftDeviation (k := k)
  let Y := hermitianMatrixOfCoordinates (n := k+1)
  have hg : Continuous g := continuous_ginibreFrameTriangular_allRanks
  have hA : Continuous A := (hg.matrix_mul hg.matrix_conjTranspose).sub continuous_const
  have hY : Continuous Y := continuous_hermitianMatrixOfCoordinates _
  have hOne : Continuous (fun x : X ↦ 1 + A x) := continuous_const.add hA
  have h₁ := (Complex.continuous_re.comp hA.matrix_trace).measurable
  have h₂ := Real.measurable_log.comp (Complex.continuous_re.comp
    hOne.matrix_det).measurable
  have h₃ := (Complex.continuous_re.comp (hY.matrix_mul hY).matrix_trace).measurable
  have h : Measurable (ginibreFrameLogGramCoboundary (k := k)) :=
    (h₁.sub h₂).sub (h₃.div_const _)
  unfold crossoverPositivePairCoordinateRemainder crossoverPositivePairSymmetricRemainder
  exact ((measurable_ginibreFramePairRemainder q).add
    (((h.comp measurable_fst).sub (h.comp measurable_snd)).const_mul _)).comp
      (ginibreFramePairComponentMap k).continuous.measurable

def crossoverPositiveDefectHaarCharacter (k : ℕ) : GinibreHermitianComponent (k+1) → ℝ
  | .inl j => (k:ℝ)-2*(j.val:ℝ)
  | .inr _ => 0

theorem sum_crossoverPositiveDefectHaarCharacter (x : K → ℝ) :
    (∑ p, crossoverPositiveDefectHaarCharacter k p * x p) =
      ginibreFrameHaarLogDensity (ginibreHermitianTangentOfComponents x) := by
  simp only [Fintype.sum_sum_type,crossoverPositiveDefectHaarCharacter,zero_mul,Finset.sum_const_zero,
    add_zero,ginibreFrameHaarLogDensity,ginibreHermitianTangentOfComponents,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right]

set_option maxHeartbeats 4200000 in
theorem exists_crossoverPositiveRetainedLikelihood_bound (k : ℕ) {δ c : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ r C W₀ : ℝ, 0 < r ∧ 0 < C ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i, e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → W₀ ≤ W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin n)),
        let A := crossoverPositiveDefectPrecision k q c D
        let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘
          ginibreEuclideanClip ε)
        let H (x : Fin n × GinibreHermitianComponent (k+1) → ℝ) :=
          ∑ i ∈ Dᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p * x (i,p)
        (∫⁻ x : Fin n × GinibreHermitianComponent (k+1) → ℝ,
          ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)))) ≤
          ENNReal.ofReal (Real.exp (C*((n:ℝ)/W+(n:ℝ)/Real.sqrt W))) *
            ∫⁻ x : Fin n × GinibreHermitianComponent (k+1) → ℝ,
              ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x))) := by
  let a := min (δ/9) c
  let B := 1 + ∑ p : GinibreHermitianComponent (k+1), |crossoverPositiveDefectHaarCharacter k p|
  have ha : 0 < a := lt_min (by positivity) hc
  have hB : 0 < B := by unfold B; positivity
  let W₀ := (max (4*B) (2/a))^2
  have hM : 0 < max (4*B) (2/a) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hW₀ : 0 < W₀ := sq_pos_of_pos hM
  obtain ⟨r,C₀,hr,hC₀,hTilt⟩ := exists_crossoverPositiveDefectTilt_bound k hδ hδ₁ hc hc₁
    (P := 2) (by norm_num)
  let C₁ := ((2*B)^2/2+a⁻¹)*(Fintype.card (GinibreHermitianComponent (k+1)):ℝ)/2
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  let C := C₀+C₁
  refine ⟨r,C,W₀,hr,add_pos_of_pos_of_nonneg hC₀ hC₁,hW₀,?_⟩
  intro n e he q W ε hq hBulk hWidth hε hCut D I A F H
  let J := Fin n × GinibreHermitianComponent (k+1)
  let V := EuclideanSpace ℝ J
  have hW : 0 < W := hW₀.trans_le hWidth
  have hWidth' : max (4*B) (2/a) ≤ Real.sqrt W := by
    have h := Real.sqrt_le_sqrt hWidth
    simpa only [W₀,Real.sqrt_sq hM.le] using h
  have hBa : 4*B ≤ Real.sqrt W := (le_max_left _ _).trans hWidth'
  have hAa : 2 ≤ a*Real.sqrt W := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hWidth')
  have hP := posDef_crossoverPositiveDefectPrecision k hq hδ hδ₁ hBulk hc hc₁ D
  let μ := multivariateGaussian (0:V) ((2*W)⁻¹ • A⁻¹)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  let G (z : V) := ENNReal.ofReal (Real.exp (-W*F z))
  have hG : Measurable G := (Real.continuous_exp.measurable.comp (hF.const_mul _)).ennreal_ofReal
  have hS : |-2*W| ≤ 2*W := by rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  have hTilt' := hTilt e he hq hBulk hW hε hCut D I (-2*W) hS
  have hg (z : V) : G z ^ 2 = ENNReal.ofReal (Real.exp (-2*W*F z)) := by
    unfold G
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    ring
  have hG₂ : (∫⁻ z, G z^2 ∂μ) ≤ ENNReal.ofReal (Real.exp (C₀*(n:ℝ)/W)) := by
    simp_rw [hg]
    exact (ofReal_integral_eq_lintegral_ofReal hTilt'.1
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) ▸ ENNReal.ofReal_le_ofReal hTilt'.2
  have hZ := lintegral_crossoverGaussianLinear_and_test_le hP hW ha
    (crossoverPositiveDefectPrecision_lower k hq hδ hδ₁ hBulk hc₁ D) hBa hAa G hG _ hG₂
  have hH (x : J → ℝ) : H x ≤ ∑ j : J, (B*|x j|+B*(x j)^2) := by
    have hC (p : GinibreHermitianComponent (k+1)) : |crossoverPositiveDefectHaarCharacter k p| ≤ B :=
      (Finset.single_le_sum (fun a _ ↦ abs_nonneg (crossoverPositiveDefectHaarCharacter k a))
        (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    have hTerm (i : Fin n) (p : GinibreHermitianComponent (k+1)) :
        crossoverPositiveDefectHaarCharacter k p*x (i,p) ≤ B*|x (i,p)|+B*(x (i,p))^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hC p) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    unfold H
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ hTerm i p).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        Finset.sum_nonneg fun p _ ↦ by positivity)
  refine (lintegral_mono (g := fun x : J → ℝ ↦ G (toLp 2 x) * ENNReal.ofReal
    (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))) fun x ↦ ?_).trans (hZ.trans ?_)
  · change _ ≤ ENNReal.ofReal (Real.exp (-W*F (toLp 2 x))) *
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hH x]))
  · rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have he : ((2*B)^2/2+a⁻¹)*((n:ℝ)*Fintype.card (GinibreHermitianComponent (k+1))) /
        (2*Real.sqrt W) = C₁*((n:ℝ)/Real.sqrt W) := by
      unfold C₁
      field_simp [Real.sqrt_ne_zero'.mpr hW]
    rw [he,mul_div_assoc C₀]
    have h₁ : 0 ≤ (n:ℝ)/W := by positivity
    have h₂ : 0 ≤ (n:ℝ)/Real.sqrt W := by positivity
    dsimp only [C]
    nlinarith only [mul_nonneg hC₀.le h₁,mul_nonneg hC₀.le h₂,mul_nonneg hC₁ h₁]

end NHBandPoisson
