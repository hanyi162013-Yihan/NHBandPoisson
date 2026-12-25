module

public import NHBandPoisson.RingBlockMassSecondOrderBounds
public import NHBandPoisson.QuadraticRingPathExponentialMoments
public import NHBandPoisson.EigenlineBlockMassSecondOrderMarks

/-! The finite quadratic ring gives width-uniform bounds on every fixed
positive integer participation moment in the sublinear-width-ratio regime. -/

@[expose] public noncomputable section

open Filter MeasureTheory

namespace NHBandPoisson

theorem exists_integral_pow_quadraticRingBlockMassSecondOrder_fst_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (p : ℕ) (hp : 0 < p) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
      ∀ k : ℕ, ((k+1:ℕ):ℝ) ≤ W →
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        (∫ y, (ringBlockMassSecondOrderObservation k W y).1^p ∂Q) ≤ K := by
  let a := 5*(p:ℝ)
  have ha : 0 < a := mul_pos (by norm_num) (Nat.cast_pos.mpr hp)
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_mul_norm_quadraticRingInterpolatedPathLaw_le hδ hδ' ha
  refine ⟨(8:ℝ)^p*C,by positivity,?_⟩
  intro q W hq hqB hW k hLen Q
  let T := ringIncrementPathReadout (k+1) (Real.sqrt (W/((k+1:ℕ):ℝ)))
  let F (y : RingIncrements (k+1)) := (ringBlockMassSecondOrderObservation k W y).1^p
  let G (f : C(unitInterval, ℝ)) := Real.exp (a*‖f‖)
  let P := (quadraticRingInterpolatedPathLaw q W (k+1) : Measure C(unitInterval, ℝ))
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hG : Measurable G := (show Continuous G by unfold G; fun_prop).measurable
  have hF : Measurable F := ((measurable_ringBlockMassSecondOrderObservation k W).fst).pow_const p
  have hMap : Q.map T = P := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path q W k)
  obtain ⟨hIP,hJP⟩ := hExp hq hqB hW (Nat.succ_pos k)
  have hI : Integrable (fun y ↦ G (T y)) Q :=
    (integrable_map_measure hG.aestronglyMeasurable hT.aemeasurable).mp (hMap.symm ▸ hIP)
  have hJ : (∫ y, G (T y) ∂Q) ≤ C := by
    rw [← integral_map hT.aemeasurable hG.aestronglyMeasurable,hMap]
    exact hJP
  have hF₀ (y : RingIncrements (k+1)) : 0 ≤ F y := by
    have hO := ringBlockMassSecondOrderObservation_order k hW.le y
    exact pow_nonneg (hO.1.trans hO.2.1) p
  have hBound (y : RingIncrements (k+1)) : F y ≤ (8:ℝ)^p*G (T y) := by
    have hO := ringBlockMassSecondOrderObservation_order k hW.le y
    have h := pow_le_pow_left₀ (hO.1.trans hO.2.1)
      (ringBlockMassSecondOrderObservation_fst_le_norm_exponential k hW hLen y) p
    refine h.trans_eq ?_
    unfold G
    rw [mul_pow,← Real.exp_nat_mul]
    congr 1
    apply congrArg Real.exp
    dsimp [a]
    ring
  have hFI : Integrable F Q := (hI.const_mul ((8:ℝ)^p)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hF₀ y)]; exact hBound y)
  change (∫ y, F y ∂Q) ≤ _
  calc
    _ ≤ ∫ y, (8:ℝ)^p*G (T y) ∂Q :=
      integral_mono hFI (hI.const_mul _) hBound
    _ = (8:ℝ)^p*(∫ y, G (T y) ∂Q) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)

end NHBandPoisson
