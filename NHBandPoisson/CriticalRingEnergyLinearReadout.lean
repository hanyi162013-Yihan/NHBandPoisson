module

public import NHBandPoisson.CyclicCenteredInnovationSymmetry
public import NHBandPoisson.RingSmoothClippedEnergyGradientLipschitz
public import NHBandPoisson.RingSmoothClippedEnergyConcentration
public import NHBandPoisson.GaussianProjectionTiltStability
public import NHBandPoisson.QuadraticOpenBulkEndpoint

/-! The nonlinear energy tilt changes bounded tests of any linear
readout of the ring increments by a dimension-independent error. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

namespace NHBandPoisson

theorem ringSmoothClippedEnergyLogRatio_rotate {ℓ : ℕ} (q W T : ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    ringSmoothClippedEnergyLogRatio q W T (cyclicGaussianRotate ℓ x) =
      ringSmoothClippedEnergyLogRatio q W T x := by
  let e := (finRotate ℓ).symm
  let y (i : Fin ℓ) := openPathSmoothScaledClip W T (x i)
  have hp : periodicEnergy q (y ∘ e) = periodicEnergy q y :=
    Equiv.sum_comp e (fun i ↦ localEnergy q (y (e i)) (y i))
  have hq : quadraticRingEnergy q (y ∘ e) = quadraticRingEnergy q y := by
    rw [quadraticRingEnergy_eq, quadraticRingEnergy_eq]
    have h₁ : (∑ i, y (e i) ^ 2) = ∑ i, y i ^ 2 := Equiv.sum_comp e (fun i ↦ y i ^ 2)
    have h₂ : (∑ i, (y (e i) - y (e (e i))) ^ 2) = ∑ i, (y i - y (e i)) ^ 2 :=
      Equiv.sum_comp e (fun i ↦ (y i - y (e i)) ^ 2)
    simp only [Function.comp_apply]
    change (1 - q) / 3 * (∑ i, y (e i) ^ 2) + (2 * q - 1) / 18 * (∑ i, (y (e i) - y (e (e i))) ^ 2) = _
    rw [h₁, h₂]
  change -W * (periodicEnergy q (y ∘ e) - quadraticRingEnergy q (y ∘ e)) =
    -W * (periodicEnergy q y - quadraticRingEnergy q y)
  rw [hp, hq]

set_option maxHeartbeats 3500000 in
theorem exists_norm_integral_dual_ringClippedEnergyTilt_sub_le_of_bulk {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {q W T : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W → 0 < T →
      2 * T ≤ Real.sqrt W → 4 * D * T ^ 3 / W ≤ 1 →
      ∀ (k : ℕ) (a : ℝ) (L : RingIncrements (k + 1) →L[ℝ] ℝ) (ψ : ℝ → ℂ),
      Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k + 1)))
      let F := ringClippedEnergyOnIncrements q W T
      ‖(∫ x, ψ (L x) ∂Q.tilted F) - ∫ x, ψ (L x) ∂Q‖ ≤
        2 * (Real.exp (4 * D * (((k + 1 : ℕ) : ℝ) / W)) / Real.exp a +
          Real.exp a * (C * T / Real.sqrt W)) := by
  obtain ⟨A, hA, hLip⟩ := exists_norm_fderiv_ringSmoothClippedEnergyLogRatio_sub_le
  obtain ⟨G, hG, hGrad⟩ := exists_norm_fderiv_ringSmoothClippedEnergyLogRatio_sq_le
  obtain ⟨D, hD, hMoment⟩ := exists_integral_exp_centered_ringClippedEnergyOnIncrements_le_of_bulk hδ hδ'
  let J := 12 / δ
  let B₀ := (5 / 2 + 2 * Real.exp (1 + Real.pi ^ 2 / 8))
  refine ⟨B₀ * A * J ^ 2, by unfold B₀ J; positivity, D, hD, ?_⟩
  intro q W T hq hBulk hW hT hTs hSmall k a L ψ hψ hψB Q F
  let ℓ := k + 1
  let E := EuclideanSpace ℝ (Fin ℓ)
  let μ := stdGaussian E
  obtain ⟨B, hB, hBR, hBOne, hSum, hLaw⟩ := exists_cyclic_quadraticRingGaussianIncrementLaw_innovation hδ hδ' hq hBulk k
  let V := (scaledCenteredRingIncrementCLM k W).comp B
  let R := ringSmoothClippedEnergyLogRatio (ℓ := ℓ) q W T
  let f : E → ℝ := R ∘ B
  let K := A * T / Real.sqrt W * J ^ 2
  have hK : 0 < K := by unfold K J; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hq' : q ≤ 1 := hBulk.trans (sub_le_self 1 hδ.le)
  have hV := V.continuous.measurable
  have hR := contDiff_ringSmoothClippedEnergyLogRatio ℓ q W T
  have hf : ContDiff ℝ 1 f := hR.comp B.contDiff
  have hF : Measurable F := measurable_ringClippedEnergyOnIncrements ℓ q W T
  have hQ : Q = μ.map V := hLaw hW
  have he : F ∘ V = f := by
    funext x
    change ringClippedEnergyOnIncrements q W T ((scaledCenteredRingIncrementCLM k W) (B x)) = R (B x)
    rw [scaledCenteredRingIncrementCLM_apply, ringClippedEnergyOnIncrements]
    have hx (i : Fin ℓ) : Real.sqrt W * (scaledCenteredRingIncrement k W (B x)).val i = B x i := by
      change Real.sqrt W * ((Real.sqrt W)⁻¹ * (((addRingMeanEquiv k).symm (B x)).1.val i)) = B x i
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hW).ne', one_mul]
      simp only [addRingMeanEquiv_symm_fst, quadraticRingCenteredIncrement, hSum, zero_div, sub_zero]
    have hx' : WithLp.toLp 2 (fun i ↦ Real.sqrt W * (scaledCenteredRingIncrement k W (B x)).val i) = B x := by
      ext i
      exact hx i
    rw [hx']
  obtain ⟨M, hM⟩ := exists_abs_ringSmoothClippedEnergyLogRatio_le hq hq' hW hT hTs ℓ
  have hfB (x : E) : |f x| ≤ M := hM (B x)
  have hDf (x : E) : fderiv ℝ f x = (fderiv ℝ R (B x)).comp B :=
    (((hR.differentiable (by norm_num) (B x)).hasFDerivAt).comp x B.hasFDerivAt).fderiv
  have hDfLip (x y : E) : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := by
    rw [hDf, hDf, ← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖fderiv ℝ R (B x) - fderiv ℝ R (B y)‖ * ‖B‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (A * T / Real.sqrt W) * ‖B x - B y‖ * ‖B‖ :=
        mul_le_mul_of_nonneg_right (hLip hq hq' hW hT hTs (B x) (B y)) (norm_nonneg _)
      _ ≤ (A * T / Real.sqrt W) * (J * ‖x - y‖) * J := by
        have h : ‖B x - B y‖ ≤ J * ‖x - y‖ := by
          rw [← map_sub]
          exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        gcongr
      _ = _ := by unfold K; ring
  let N := Real.sqrt (G / W * ((ℓ : ℕ) : ℝ) * (2 * T) ^ 4)
  have hNormR (x : E) : ‖fderiv ℝ R x‖ ≤ N := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    refine (hGrad hq hq' hW hT hTs x).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Finset.sum_le_sum (fun _ _ ↦ pow_le_pow_left₀ (le_min (abs_nonneg _) (by positivity)) (min_le_right _ _) _)).trans_eq
      (by simp [nsmul_eq_mul])
  have hGradBound (x : E) : ‖fderiv ℝ f x‖ ≤ N * J := by
    rw [hDf]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hNormR _) hB (norm_nonneg _) (Real.sqrt_nonneg _))
  have hfRot (x : E) : f (cyclicGaussianRotate ℓ x) = f x := by
    change R (B (cyclicGaussianRotate ℓ x)) = R (B x)
    rw [hBR]
    exact ringSmoothClippedEnergyLogRatio_rotate q W T (B x)
  have hfConst (x : E) (t : ℝ) : f (x + t • WithLp.toLp 2 (fun _ : Fin ℓ ↦ 1)) = f x := by
    change R (B (x + t • WithLp.toLp 2 (fun _ : Fin ℓ ↦ 1))) = R (B x)
    rw [map_add, map_smul, hBOne, smul_zero, add_zero]
  have hMean := integral_fderiv_stdGaussian_eq_zero_of_cyclic_and_constant hf hGradBound hfRot hfConst
  have hMeanF : (∫ y, F y ∂Q) = ∫ y, f y ∂μ := by
    rw [hQ, integral_map hV.aemeasurable hF.aestronglyMeasurable]
    change (∫ y, (F ∘ V) y ∂μ) = _
    rw [he]
  let j := Real.exp (4 * D * ((ℓ : ℝ) / W))
  have hj : (∫ y, Real.exp (2 * (f y - ∫ z, f z ∂μ)) ∂μ) ≤ j := by
    have hp := hMoment hq hBulk k hW hT hTs (2 : ℝ)
      (show D * 2 ^ 2 * T ^ 3 / W ≤ 1 from (by convert hSmall using 1; ring))
    have hMap : (∫ y, Real.exp (2 * (F y - ∫ z, F z ∂Q)) ∂Q) =
        ∫ y, Real.exp (2 * (f y - ∫ z, f z ∂μ)) ∂μ := by
      rw [hMeanF]
      rw [show Q = μ.map V from hQ, integral_map hV.aemeasurable (((hF.sub_const _).const_mul _).exp.aestronglyMeasurable)]
      change (∫ y, Real.exp (2 * ((F ∘ V) y - ∫ z, f z ∂μ)) ∂μ) = _
      rw [he]
    rw [← hMap]
    exact hp.trans_eq (by unfold j; congr 1; ring)
  have hTilt : Q.tilted F = (μ.tilted f).map V := by
    rw [hQ, ← map_tilted_comp_of_measurable μ hV hF, he]
  have h := norm_integral_dual_tilted_stdGaussian_sub_le hf hfB hK hDfLip hMean (Real.exp_pos _).le hj
    a (L.comp V) ψ hψ hψB
  have hψL : Measurable (fun x ↦ ψ (L x)) := hψ.comp L.continuous.measurable
  rw [hTilt, hQ, integral_map hV.aemeasurable hψL.aestronglyMeasurable,
    integral_map hV.aemeasurable hψL.aestronglyMeasurable]
  refine h.trans_eq ?_
  unfold B₀ K
  ring

end NHBandPoisson
