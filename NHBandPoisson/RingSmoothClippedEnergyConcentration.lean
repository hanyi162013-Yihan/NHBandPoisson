module

public import NHBandPoisson.RingSmoothClippedEnergyGradient
public import NHBandPoisson.CenteredRingGaussianInnovation
public import NHBandPoisson.GaussianMatrixMomentDual
public import NHBandPoisson.GaussianGradientExponentialMoment

/-! Rotation bounds the centered clipped energy moment by an exponent
of order ring length divided by width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix BigOperators ProbabilityTheory

namespace NHBandPoisson

def ringClippedEnergyOnIncrements {ℓ : ℕ} (q W T : ℝ) (x : RingIncrements ℓ) : ℝ :=
  ringSmoothClippedEnergyLogRatio q W T (WithLp.toLp 2 (fun i ↦ Real.sqrt W * x.val i))

theorem measurable_ringClippedEnergyOnIncrements (ℓ : ℕ) (q W T : ℝ) :
    Measurable (ringClippedEnergyOnIncrements (ℓ := ℓ) q W T) :=
  (contDiff_ringSmoothClippedEnergyLogRatio ℓ q W T).continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 (Fin ℓ → ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp measurable_subtype_coe)))

theorem ringClippedEnergyOnIncrements_eq_of_mem_cube {ℓ : ℕ} {q W T : ℝ} (hW : 0 < W)
    {x : RingIncrements ℓ} (hx : x ∈ incrementCube ℓ (T / Real.sqrt W)) :
    ringClippedEnergyOnIncrements q W T x = -W * (periodicEnergy q x.val - quadraticRingEnergy q x.val) := by
  have hs := Real.sqrt_pos.mpr hW
  have he (i : Fin ℓ) : openPathSmoothScaledClip W T (Real.sqrt W * x.val i) = x.val i := by
    have hi : |Real.sqrt W * x.val i| ≤ T := by
      rw [abs_mul, abs_of_pos hs, mul_comm]
      exact (le_div_iff₀ hs).mp (hx i)
    rw [openPathSmoothScaledClip, openPathSmoothClipCoordinate_eq hi, ← mul_assoc,
      inv_mul_cancel₀ hs.ne', one_mul]
  unfold ringClippedEnergyOnIncrements ringSmoothClippedEnergyLogRatio
  change -W * (periodicEnergy q (fun i ↦ openPathSmoothScaledClip W T (Real.sqrt W * x.val i)) -
    quadraticRingEnergy q (fun i ↦ openPathSmoothScaledClip W T (Real.sqrt W * x.val i))) = _
  simp only [he]

theorem exists_abs_ringSmoothClippedEnergyLogRatio_le {q W T : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hW : 0 < W) (hT : 0 < T) (hTs : 2 * T ≤ Real.sqrt W) (ℓ : ℕ) :
    ∃ D : ℝ, ∀ x : EuclideanSpace ℝ (Fin ℓ), |ringSmoothClippedEnergyLogRatio q W T x| ≤ D := by
  obtain ⟨C, hC, hB⟩ := exists_periodicEnergy_cubic_error
  let s := Real.sqrt W
  let r := 2 * T / s
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ 1 := (div_le_iff₀ hs).mpr (hTs.trans_eq (one_mul _).symm)
  refine ⟨W * (C * (ℓ : ℝ) * r ^ 3), fun x ↦ ?_⟩
  let y (i : Fin ℓ) := openPathSmoothScaledClip W T (x i)
  have hy (i : Fin ℓ) : |y i| ≤ r := by
    unfold y openPathSmoothScaledClip
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left ((abs_openPathSmoothClipCoordinate_le hT _).trans (min_le_right _ _))
      (inv_nonneg.mpr hs.le)).trans_eq (by unfold r; ring)
  change |-W * (periodicEnergy q y - quadraticRingEnergy q y)| ≤ _
  rw [abs_mul, abs_neg, abs_of_pos hW]
  exact mul_le_mul_of_nonneg_left (hB q r hq hq' hr hr₁ y hy) hW.le

set_option maxHeartbeats 2000000 in
theorem exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 - δ → ∀ (k : ℕ) {W T : ℝ}, 0 < W → 0 < T → 2 * T ≤ Real.sqrt W →
      ∀ t : ℝ, C * t ^ 2 * T ^ 3 / W ≤ 1 →
      let μ := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
      let F := ringClippedEnergyOnIncrements (ℓ := k + 1) q W T
      (∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ) ≤
        Real.exp (C * t ^ 2 * (((k + 1 : ℕ) : ℝ) / W)) := by
  obtain ⟨K, hK, hInnovation⟩ := exists_quadraticRingGaussianIncrementLaw_centered_innovation_of_bulk hδ hδ'
  obtain ⟨G, hG, hGradient⟩ := exists_norm_fderiv_ringSmoothClippedEnergyLogRatio_sq_le
  obtain ⟨D, hD, hFourth⟩ := exists_gaussianMatrixImage_exp_sum_clippedFourthPower_le hK
  let p := (K ^ 2 / 2) * (Real.pi / 2) ^ 2 * G
  have hp : 0 < p := by unfold p; positivity [Real.pi_pos]
  let C := (32 * K + D + 1) * p
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro q hq hBulk k W T hW hT hTW t hSmall Q F
  have hq' : q < 1 := by linarith only [hδ, hBulk]
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let f := ringSmoothClippedEnergyLogRatio (ℓ := k + 1) q W T
  let S := scaledCenteredRingIncrement k W
  let s := Real.sqrt W
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  obtain ⟨A, hCol, hRow, hZero, hMap⟩ := hInnovation hq hBulk k
  let A' := rectangularEuclideanLinear A
  let ν := stdGaussian E
  let μ := ν.map A'
  have hQ : Q = μ.map S := hMap hW
  have hμ : μ = multivariateGaussian (0 : E) (A * Aᴴ) :=
    map_stdGaussian_rectangularEuclideanLinear A
  let : IsGaussian μ := hμ ▸ inferInstance
  have hCenter : ∀ᵐ x ∂μ, ∑ i, x i = 0 := by
    have hSM : MeasurableSet {x : E | ∑ i, x i = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (continuous_finsetSum Finset.univ
        (fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin (k + 1))).continuous)).measurable
    exact (ae_map_iff A'.continuous.measurable.aemeasurable hSM).mpr
      (ae_of_all ν fun x ↦ hZero (fun i ↦ x i))
  have hEq : ∀ᵐ x ∂μ, F (S x) = f x := by
    filter_upwards [hCenter] with x hx
    have he : WithLp.toLp 2 (fun i ↦ s * (S x).val i) = x := by
      ext i
      change s * (s⁻¹ * (((addRingMeanEquiv k).symm x).1.val i)) = x i
      simp only [addRingMeanEquiv_symm_fst, quadraticRingCenteredIncrement, hx, zero_div, sub_zero,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    exact congrArg f he
  have hS := (continuous_scaledCenteredRingIncrement k W).measurable
  have hF := measurable_ringClippedEnergyOnIncrements (k + 1) q W T
  have hMean : ∫ y, F y ∂Q = ∫ y, f y ∂μ := by
    rw [hQ, integral_map hS.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae hEq
  have hFM : Measurable (fun x ↦ Real.exp (t * (F x - ∫ y, f y ∂μ))) := ((hF.sub_const _).const_mul _).exp
  rw [hMean, hQ, integral_map hS.aemeasurable hFM.aestronglyMeasurable]
  have he : (∫ x, Real.exp (t * (F (S x) - ∫ y, f y ∂μ)) ∂μ) =
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ :=
    integral_congr_ae (hEq.mono fun x h ↦ by
      change Real.exp (t * (F (S x) - _)) = Real.exp (t * (f x - _))
      rw [h])
  rw [he]
  let b := p * t ^ 2 / W
  let U (x : E) := Real.exp (b * ∑ i, (min |x i| (2 * T)) ^ 4)
  let Z (x : E) := Real.exp ((K ^ 2 / 2) * (Real.pi / 2 * t) ^ 2 * ‖fderiv ℝ f x‖ ^ 2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hSmall' : 4 * b * (2 * T) ^ 3 * K ≤ 1 := by
    calc
      _ = (32 * K * p) * t ^ 2 * T ^ 3 / W := by unfold b; ring
      _ ≤ C * t ^ 2 * T ^ 3 / W := by
        have h : 32 * K * p ≤ C := by
          unfold C
          exact mul_le_mul_of_nonneg_right (by linarith only [hD]) hp.le
        gcongr
      _ ≤ 1 := hSmall
  have hU : Integrable U μ ∧ (∫ x, U x ∂μ) ≤ Real.exp (D * b * ((k + 1 : ℕ) : ℝ)) := by
    simpa only [Fintype.card_fin] using hFourth A hCol hRow (T := 2 * T) (b := b)
      (by positivity) hb hSmall'
  have hDom (x : E) : Z x ≤ U x := by
    unfold Z U
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hGradient hq hq'.le hW hT hTW x)
      (show 0 ≤ (K ^ 2 / 2) * (Real.pi / 2 * t) ^ 2 by positivity)
    refine h.trans_eq ?_
    unfold b p
    ring
  have hf : ContDiff ℝ 1 f := contDiff_ringSmoothClippedEnergyLogRatio _ q W T
  have hZM : Measurable Z :=
    ((((hf.continuous_fderiv (by norm_num)).norm.pow 2).const_smul
      ((K ^ 2 / 2) * (Real.pi / 2 * t) ^ 2)).measurable.exp)
  have hZI : Integrable Z μ := hU.1.mono' hZM.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hDom x)
  obtain ⟨M, hM⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le hq hq'.le hW hT hTW (k + 1)
  have hμ₀ : μ[id] = 0 := by rw [hμ]; exact integral_id_multivariateGaussian'
  have hR := integral_exp_centered_gaussian_le_integral_exp_fderiv_sq hμ₀ hf hM
    (gaussianMatrixImage_exp_dual_le A hK.le hCol hRow) t hZI
  refine hR.trans ((integral_mono hZI hU.1 hDom).trans (hU.2.trans ?_))
  apply Real.exp_le_exp.mpr
  have hDC : D * p ≤ C := by
    unfold C
    exact mul_le_mul_of_nonneg_right (by linarith only [hK]) hp.le
  calc
    _ = (D * p) * t ^ 2 * (((k + 1 : ℕ) : ℝ) / W) := by unfold b; ring
    _ ≤ _ := by gcongr

theorem exists_integral_exp_centered_ringClippedEnergyOnIncrements_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ C > (0 : ℝ), ∀ (k : ℕ) {W T : ℝ}, 0 < W → 0 < T → 2 * T ≤ Real.sqrt W →
      ∀ t : ℝ, C * t ^ 2 * T ^ 3 / W ≤ 1 →
      let μ := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
      let F := ringClippedEnergyOnIncrements (ℓ := k + 1) q W T
      (∫ x, Real.exp (t * (F x - ∫ y, F y ∂μ)) ∂μ) ≤
        Real.exp (C * t ^ 2 * (((k + 1 : ℕ) : ℝ) / W)) := by
  obtain ⟨C, hC, h⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk
    (sub_pos.mpr hq') (sub_le_self 1 hq)
  exact ⟨C, hC, h hq (by ring_nf; exact le_rfl)⟩

end NHBandPoisson
