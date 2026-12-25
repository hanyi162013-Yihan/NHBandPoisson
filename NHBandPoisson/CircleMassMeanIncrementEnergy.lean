module

public import NHBandPoisson.CircleMassCovarianceFourierSeries
public import NHBandPoisson.CriticalRingMassQuadraticVariationLower

/-! Stationarity identifies the expected quadratic variation of a
periodic profile with the covariance increment at the mesh spacing. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem integrable_centeredCircleMassEval_mul
    (S : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (S : Measure C(UnitAddCircle, ℝ)))
    (u v : UnitAddCircle) :
    Integrable (fun f : C(UnitAddCircle, ℝ) ↦ (f u-1)*(f v-1)) (S : Measure C(UnitAddCircle, ℝ)) := by
  have hC : Continuous (fun f : C(UnitAddCircle, ℝ) ↦ (f u-1)*(f v-1)) :=
    ((continuous_eval_const u).sub continuous_const).mul ((continuous_eval_const v).sub continuous_const)
  refine ((hN.add (integrable_const 1)).const_mul 2).mono' hC.aestronglyMeasurable ?_
  apply ae_of_all
  intro f
  have h (t : UnitAddCircle) : ‖f t-1‖ ≤ ‖f‖+1 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add (f.norm_coe_le_norm t) le_rfl)
  change ‖(f u-1)*(f v-1)‖ ≤ 2*(‖f‖^2+1)
  rw [norm_mul]
  exact (mul_le_mul (h u) (h v) (norm_nonneg _) (by positivity)).trans
    (by nlinarith [sq_nonneg (‖f‖-1)])

theorem integral_circleMassIncrementSq_eq_covarianceDifference
    (S : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (S : Measure C(UnitAddCircle, ℝ)))
    (hStat : ∀ a : UnitAddCircle, S.map (circleMassTranslate a) = S) (t : UnitAddCircle) :
    let μ := (S : Measure C(UnitAddCircle, ℝ))
    let K := circleMassCovariancePath μ
    (∫ f, (f t-f 0)^2 ∂μ) = 2*((K 0).re-(K t).re) := by
  intro μ K
  have h0 := integrable_centeredCircleMassEval_mul S hN 0 0
  have h1 := integrable_centeredCircleMassEval_mul S hN t t
  have h01 := integrable_centeredCircleMassEval_mul S hN 0 t
  let G (f : C(UnitAddCircle, ℝ)) := (f 0-1)*(f 0-1)
  have hMap : μ.map (circleMassTranslate t) = μ := congrArg ProbabilityMeasure.toMeasure (hStat t)
  have hA : Continuous (fun f : C(UnitAddCircle, ℝ) ↦ f 0-1) :=
    (continuous_eval_const (0:UnitAddCircle)).sub continuous_const
  have hG : Continuous G := hA.mul hA
  have he : (∫ f, (f t-1)*(f t-1) ∂μ) = ∫ f, G f ∂μ := by
    calc
      _ = ∫ f, G (circleMassTranslate t f) ∂μ := by
        apply integral_congr_ae
        apply ae_of_all
        intro f
        change _ = (f (0+t)-1)*(f (0+t)-1)
        rw [zero_add]
      _ = ∫ f, G f ∂μ.map (circleMassTranslate t) :=
        (integral_map (continuous_circleMassTranslate t).measurable.aemeasurable hG.aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  have hCov (u : UnitAddCircle) : (K u).re = ∫ f, (f 0-1)*(f u-1) ∂μ := by
    unfold K
    rw [circleMassCovariancePath_apply S hN u,integral_complex_ofReal,Complex.ofReal_re]
  calc
    _ = ∫ f, (f t-1)*(f t-1)+(f 0-1)*(f 0-1)-2*((f 0-1)*(f t-1)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun f ↦ by ring
    _ = _ := by
      have hs := integral_sub (h1.add h0) (h01.const_mul 2)
      change (∫ f, (f t-1)*(f t-1)+(f 0-1)*(f 0-1)-2*((f 0-1)*(f t-1)) ∂μ) =
        (∫ f, (f t-1)*(f t-1)+(f 0-1)*(f 0-1) ∂μ) - ∫ f, 2*((f 0-1)*(f t-1)) ∂μ at hs
      rw [hs,integral_add h1 h0,integral_const_mul,he,hCov 0,hCov t]
      dsimp only [G]
      ring

theorem integral_gridIncrementSquareSum_eq_covarianceDifference
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ a : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate a) = R.map ringPeriodicPath)
    {N : ℕ} (t : Fin (N+1) → unitInterval)
    (hStep : ∀ i : Fin N, (t i.succ:ℝ)-(t i.castSucc:ℝ) = (N:ℝ)⁻¹) :
    let σ := R.map ringPeriodicPath
    let K := circleMassCovariancePath (σ : Measure C(UnitAddCircle, ℝ))
    let h : UnitAddCircle := ((((N:ℝ))⁻¹ : ℝ) : UnitAddCircle)
    (∫ f, (∑ i : Fin N, (f (t i.succ)-f (t i.castSucc))^2) ∂(R : Measure C(unitInterval, ℝ))) =
      2*(N:ℝ)*((K 0).re-(K h).re) := by
  intro S K h
  let μ := (R : Measure C(unitInterval, ℝ))
  let ν := (S : Measure C(UnitAddCircle, ℝ))
  let hR := (N:ℝ)⁻¹
  let F (f : C(UnitAddCircle, ℝ)) := (f h-f 0)^2
  have hF : Continuous F := ((continuous_eval_const h).sub (continuous_eval_const (0:UnitAddCircle))).fun_pow 2
  let I (i : Fin N) (f : C(unitInterval, ℝ)) := (f (t i.succ)-f (t i.castSucc))^2
  have hI (i : Fin N) : Integrable (I i) μ := by
    have hC : Continuous (I i) :=
      ((continuous_eval_const (t i.succ)).sub (continuous_eval_const (t i.castSucc))).fun_pow 2
    refine (hN.const_mul 4).mono' hC.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    change ‖(f (t i.succ)-f (t i.castSucc))^2‖ ≤ 4*‖f‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (norm_sub_le (f (t i.succ)) (f (t i.castSucc))).trans
      (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.norm_eq_abs,sq_abs] at hs
    exact hs.trans_eq (by ring)
  have hEq (i : Fin N) : (∫ f, I i f ∂μ) = ∫ f, F f ∂ν := by
    let a : UnitAddCircle := ((t i.castSucc : ℝ) : UnitAddCircle)
    let b : UnitAddCircle := ((t i.succ : ℝ) : UnitAddCircle)
    have hab : h+a = b := by
      have he := hStep i
      have he' : (t i.succ : ℝ) = hR+t i.castSucc := by linarith only [he]
      change (hR:UnitAddCircle)+a = b
      unfold a b
      rw [← AddCircle.coe_add,← he']
    have hT : Measurable (circleMassTranslate a) := (continuous_circleMassTranslate a).measurable
    have hMap : ν.map (circleMassTranslate a) = ν :=
      congrArg ProbabilityMeasure.toMeasure (hStat a)
    calc
      _ = ∫ f, F (circleMassTranslate a (ringPeriodicPath f)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hLoop] with f hf
        change I i f = (ringPeriodicPath f (h+a)-ringPeriodicPath f (0+a))^2
        rw [hab,zero_add]
        unfold a b
        rw [ringPeriodicPath_apply_coe_of_loop f hf,ringPeriodicPath_apply_coe_of_loop f hf]
      _ = ∫ f, F (circleMassTranslate a f) ∂ν := by
        unfold ν S μ
        rw [ProbabilityMeasure.toMeasure_map]
        exact (integral_map (f := F ∘ circleMassTranslate a)
          continuous_ringPeriodicPath.measurable.aemeasurable
          (hF.measurable.comp hT).aestronglyMeasurable).symm
      _ = ∫ f, F f ∂ν.map (circleMassTranslate a) :=
        (integral_map hT.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  change (∫ f, ∑ i, I i f ∂μ) = _
  rw [integral_finsetSum _ (fun i _ ↦ hI i)]
  simp only [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (N:ℝ)*(∫ f, (f h-f 0)^2 ∂ν) = _
  rw [integral_circleMassIncrementSq_eq_covarianceDifference S (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat h]
  ring
theorem integral_unitDyadicQuadraticVariation_eq_covarianceDifference
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ a : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate a) = R.map ringPeriodicPath)
    (m : ℕ) :
    let σ := R.map ringPeriodicPath
    let K := circleMassCovariancePath (σ : Measure C(UnitAddCircle, ℝ))
    let h : UnitAddCircle := ((((2:ℝ)^m)⁻¹ : ℝ) : UnitAddCircle)
    (∫ f, unitDyadicQuadraticVariation m f ∂(R : Measure C(unitInterval, ℝ))) =
      2*(2:ℝ)^m*((K 0).re-(K h).re) := by
  simpa only [unitDyadicQuadraticVariation,unitDyadicPathIncrements,Nat.cast_pow,Nat.cast_ofNat] using
    integral_gridIncrementSquareSum_eq_covarianceDifference R hN hLoop hStat
      (unitDyadicGrid m) (unitDyadicGrid_adjacent_sub m)

theorem integral_unitIntervalMassIncrementSq_eq_covarianceDifference
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ a : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate a) = R.map ringPeriodicPath)
    (t : unitInterval) :
    let σ := R.map ringPeriodicPath
    let K := circleMassCovariancePath (σ : Measure C(UnitAddCircle, ℝ))
    (∫ f, (f t-f 0)^2 ∂(R : Measure C(unitInterval, ℝ))) =
      2*((K 0).re-(K ((t:ℝ):UnitAddCircle)).re) := by
  intro S K
  let μ := (R : Measure C(unitInterval, ℝ))
  let ν := (S : Measure C(UnitAddCircle, ℝ))
  let u := ((t:ℝ):UnitAddCircle)
  let F (f : C(UnitAddCircle, ℝ)) := (f u-f 0)^2
  have hF : Continuous F := ((continuous_eval_const u).sub (continuous_eval_const (0:UnitAddCircle))).fun_pow 2
  calc
    _ = ∫ f, F (ringPeriodicPath f) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hLoop] with f hf
      have h0 : ringPeriodicPath f 0 = f 0 := by
        simpa only [show ((0:unitInterval):ℝ) = 0 from rfl,AddCircle.coe_zero] using
          ringPeriodicPath_apply_coe_of_loop f hf 0
      simp only [F,u,h0,ringPeriodicPath_apply_coe_of_loop f hf t]
    _ = ∫ f, F f ∂ν :=
      (integral_map continuous_ringPeriodicPath.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := integral_circleMassIncrementSq_eq_covarianceDifference S
      (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat u

end NHBandPoisson
