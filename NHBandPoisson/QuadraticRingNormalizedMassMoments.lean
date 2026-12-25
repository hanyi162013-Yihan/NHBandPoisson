module

public import NHBandPoisson.FiniteRingMassProfileNormBounds
public import NHBandPoisson.QuadraticRingPathExponentialMoments

/-! Fixed moments of the normalized mass profile are uniformly
bounded for quadratic rings with bounded length-to-width ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory

namespace NHBandPoisson

theorem exists_integral_norm_pow_quadraticRingScaledBlockMassReadout_le
    {δ A : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hA : 0 < A) (p : ℕ) (hp : 0 < p) :
    ∃ K > (0:ℝ), ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → ∀ k : ℕ,
      ((k+1:ℕ):ℝ)/W ≤ A →
        let Q := (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1)))
        (∫ y, ‖ringScaledBlockMassReadout (k+1) W y‖^p ∂Q) ≤ K := by
  let c := 2*Real.sqrt A*(p:ℝ)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hA)) (Nat.cast_pos.mpr hp)
  obtain ⟨K,hK,hExp⟩ := exists_integral_exp_mul_norm_quadraticRingInterpolatedPathLaw_le hδ hδ' hc
  refine ⟨K,hK,?_⟩
  intro q W hq hqB hW k hRatio Q
  let ℓ := k+1
  let T := ringIncrementPathReadout ℓ (Real.sqrt (W/(ℓ:ℝ)))
  let s := Real.sqrt ((ℓ:ℝ)/W)
  let F (y : RingIncrements ℓ) := ‖ringScaledBlockMassReadout ℓ W y‖^p
  let G (f : C(unitInterval, ℝ)) := Real.exp (c*‖f‖)
  let P := (quadraticRingInterpolatedPathLaw q W ℓ : Measure C(unitInterval, ℝ))
  have hT : Measurable T := (continuous_ringIncrementPathReadout _ _).measurable
  have hG : Measurable G := (show Continuous G by unfold G; fun_prop).measurable
  have hF : Measurable F := ((continuous_ringScaledBlockMassReadout (Nat.succ_pos k) W).norm.pow p).measurable
  have hMap : Q.map T = P := congrArg ProbabilityMeasure.toMeasure
    (quadraticRingGaussianIncrementLaw_map_path q W k)
  obtain ⟨hI,hJ⟩ := hExp hq hqB hW (Nat.succ_pos k)
  have hI' : Integrable (fun y ↦ G (T y)) Q :=
    (integrable_map_measure hG.aestronglyMeasurable hT.aemeasurable).mp (hMap.symm ▸ hI)
  have hJ' : (∫ y, G (T y) ∂Q) ≤ K := by
    rw [← integral_map hT.aemeasurable hG.aestronglyMeasurable,hMap]
    exact hJ
  have hB (y : RingIncrements ℓ) : F y ≤ G (T y) := by
    have hNorm : ‖ringScaledBlockMassReadout ℓ W y‖ ≤ Real.exp (2*s*‖T y‖) :=
      norm_ringScaledBlockMassPath_le_exp (Nat.succ_pos k) (Real.sqrt_nonneg _) (T y)
    have h := pow_le_pow_left₀ (norm_nonneg _) hNorm p
    refine h.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hs : s ≤ Real.sqrt A := Real.sqrt_le_sqrt hRatio
    have he : (p:ℝ)*(2*s*‖T y‖) = 2*s*(p:ℝ)*‖T y‖ := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hFI : Integrable F Q := hI'.mono' hF.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hB y)
  exact (integral_mono hFI hI' hB).trans hJ'

end NHBandPoisson
