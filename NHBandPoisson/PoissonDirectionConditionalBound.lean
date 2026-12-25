module

public import NHBandPoisson.PoissonDirectionConditionalRefresh
public import NHBandPoisson.PoissonDirectionLaws

/-! Equation (6.6). The nonnegative conditional expectation permits any
matrix determined by the exterior, even if its squared norm is not integrable.
For deterministic matrices we also obtain ordinary real conditional expectation. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory Matrix

namespace NHBandPoisson

variable {W L n : ℕ} {a : Fin n} {I : Type*} [Fintype I]

def directionClippedSquare (w : ℂ) (c : ℝ) (A : Matrix I (RevisedCoreIndex W a) ℂ)
    (u : DirectionWindow W a) : ℝ :=
  if directionEnergy w u ≤ 1-c then ‖A.toEuclideanLin u‖^2 / ‖u‖^2 else 0

theorem directionClippedSquare_nonneg (w : ℂ) (c : ℝ)
    (A : Matrix I (RevisedCoreIndex W a) ℂ) (u : DirectionWindow W a) :
    0 ≤ directionClippedSquare w c A u := by
  unfold directionClippedSquare
  split <;> positivity

theorem directionClippedSquare_ofReal (hW : 0<W) (w : ℂ) (c : ℝ)
    (A : Matrix I (RevisedCoreIndex W a) ℂ) (u : DirectionWindow W a) :
    ENNReal.ofReal (directionClippedSquare w c A u) =
      ENNReal.ofReal (matrixSquareMass A / W) * directionObservable w c A u := by
  unfold directionClippedSquare directionObservable
  split
  · rw [← ENNReal.ofReal_mul (div_nonneg (matrixSquareMass_nonneg _) (by positivity))]
    congr 1
    by_cases h : ‖A.toEuclideanLin u‖ = 0
    · simp [revisedCoreDirection,h]
    have hp := (revisedCoreHS_pos_of_action hW (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).1
    have he : matrixSquareMass A / W = (revisedCoreHS W A)^2 := by
      rw [revisedCoreHS,div_pow,Real.sq_sqrt (matrixSquareMass_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [he,revisedCoreDirection,div_pow,mul_pow,mul_comm _ (‖u‖^2),← div_div,
      mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  · simp

theorem direction_conditional_nonneg {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    (hW : 0<W) (r : Fin L) (hr : MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    {w : ℂ} {u : BandMatrix W L → DirectionWindow W a} (hu : Measurable u)
    (h : ∀ᵐ X ∂μ, DirectionLineLaw μ (fun Y ↦ u (directionRefresh r (X,Y))) w)
    {c : ℝ} (hc : 0<c) (hc' : c≤1)
    {A : BandMatrix W L → Matrix I (RevisedCoreIndex W a) ℂ}
    (hA : Measurable[directionExteriorRows W r] A) :
    ∀ᵐ X ∂μ, μ⁻[fun Y ↦ ENNReal.ofReal (directionClippedSquare w c (A Y) (u Y)) |
      directionExteriorRows W r] X ≤
        ENNReal.ofReal ((48/c^2) * matrixSquareMass (A X) / W) := by
  obtain ⟨hm,hfix⟩ := measurable_directionExteriorRows_iff.mp hA
  have hF : Measurable (fun X ↦ ENNReal.ofReal (directionClippedSquare w c (A X) (u X))) := by
    simp_rw [directionClippedSquare_ofReal hW]
    exact ((measurable_matrixSquareMass.comp hm).div_const _).ennreal_ofReal.mul
      (measurable_directionObservable_comp w c hm hu)
  filter_upwards [direction_conditional_refresh r hr hF,h] with X hX hline
  rw [hX]
  simp_rw [hfix,directionClippedSquare_ofReal hW]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (hline.bound (A X) hc hc') zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (div_nonneg (matrixSquareMass_nonneg _) (by positivity))]
  congr 1
  unfold directionBound
  ring

theorem direction_conditional_real {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    (hW : 0<W) (r : Fin L) (hr : MeasurePreserving (directionRefresh r) (μ.prod μ) μ)
    {w : ℂ} {u : BandMatrix W L → DirectionWindow W a} (hu : Measurable u)
    (h : ∀ᵐ X ∂μ, DirectionLineLaw μ (fun Y ↦ u (directionRefresh r (X,Y))) w)
    {c : ℝ} (hc : 0<c) (hc' : c≤1) (A : Matrix I (RevisedCoreIndex W a) ℂ) :
    Integrable (fun X ↦ directionClippedSquare w c A (u X)) μ ∧
    ∀ᵐ X ∂μ, μ[fun Y ↦ directionClippedSquare w c A (u Y) | directionExteriorRows W r] X ≤
      (48/c^2) * matrixSquareMass A / W := by
  let F (X : BandMatrix W L) := directionClippedSquare w c A (u X)
  let G (X : BandMatrix W L) := ENNReal.ofReal (F X)
  have hG : Measurable G := by
    unfold G F
    simp_rw [directionClippedSquare_ofReal hW]
    exact measurable_const.mul (measurable_directionObservable_comp w c
      (A:=fun _ ↦ A) measurable_const hu)
  have hF0 : ∀ X, 0 ≤ F X := fun _ ↦ directionClippedSquare_nonneg _ _ _ _
  have hF : Measurable F := by
    simpa only [G,ENNReal.toReal_ofReal (hF0 _)] using hG.ennreal_toReal
  have hle := direction_conditional_nonneg hW r hr hu h hc hc' (A:=fun _ ↦ A) measurable_const
  have hfin : (∫⁻ X, G X ∂μ) < ∞ := by
    rw [← lintegral_condLExp (directionExteriorRows_le W r)]
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)).mpr hfin⟩
  refine ⟨hi,?_⟩
  filter_upwards [hle,condLExp_ofReal (directionExteriorRows W r) hi (ae_of_all _ hF0)]
    with X hX hx
  rw [hx] at hX
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg
    (mul_nonneg (by positivity) (matrixSquareMass_nonneg _)) (by positivity))).mp hX

end NHBandPoisson
