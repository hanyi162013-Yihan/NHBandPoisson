module

public import NHBandPoisson.PinnedWeightPolynomialBound
public import NHBandPoisson.PinnedWeightMean

/-! At boundary pins a direct moment bound controls either weight, with
the same width polynomial used for the interior comparison. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_gaussianPinnedSampleWeight_le_of_spatial_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ))
    (hW : 0<W) (z : ℂ) (a : Site W ℓ) (ha : R a.1 a.1) (k : ℕ) (hk : 1≤k) (hk' : k≤2)
    {q C c : ℝ} (hq : 0≤q) (hq' : q≤1/2) (hc : 0<c) (d : Site W ℓ → ℕ)
    (hSum : ∑ i,Real.exp (-(((c/12)/W)/8)*(d i:ℝ)) ≤ pinnedWeightDecaySumBound W ((c/12)/W))
    (hSp : ∀ i,
      (∫⁻ p,scalarSquarePower q (gaussianPinnedSampleLeft R z a p i) ∂gaussianPinnedSampleLaw R a μ)≤
        ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-((c/12)/W)*(d i:ℝ))) ∧
      (∫⁻ p,scalarSquarePower q (gaussianPinnedSampleRight R z a p i) ∂gaussianPinnedSampleLaw R a μ)≤
        ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-((c/12)/W)*(d i:ℝ)))) :
    (∫⁻ p,ENNReal.ofReal (gaussianPinnedSampleWeight R z a k p) ∂gaussianPinnedSampleLaw R a μ) ≤
      ENNReal.ofReal (pinnedWeightDecayConstant C c*(W:ℝ)^636) := by
  let ν := gaussianPinnedSampleLaw R a μ
  let u := gaussianPinnedSampleLeft R z a
  let v := gaussianPinnedSampleRight R z a
  let T (p : GaussianPinnedSample R a) := (normalizedPinnedOuterProduct R (u p) (v p)).trace
  let P := pinnedVectorPrefactor W C c
  let t := (c/12)/(W:ℝ)
  let K := pinnedWeightDecaySumBound W t
  let A := (3*(W:ℝ))^k
  have hP : 1≤P := one_le_pinnedVectorPrefactor hW C hc.le
  have ht : 0<t := by dsimp [t]; positivity
  have hK : 1≤K := one_le_pinnedWeightDecaySumBound hW ht
  have hW₁ : 1≤(W:ℝ) := by exact_mod_cast hW
  have hT : Measurable (fun p ↦ ENNReal.ofReal (‖T p‖^(2*k))) :=
    ENNReal.measurable_ofReal.comp ((measurable_normalizedPinnedOuterProduct_trace R u v
      (measurable_gaussianPinnedSampleLeft_apply R z a)
      (measurable_gaussianPinnedSampleRight_apply R z a)).norm.pow_const (2*k))
  have hMoment := lintegral_ofReal_normalizedTrace_pow_le_spatial ν R u v a ha
    (gaussianPinnedSampleLeft_at_pin R z a) (gaussianPinnedSampleRight_at_pin R z a)
    (measurable_gaussianPinnedSampleLeft_apply R z a) (measurable_gaussianPinnedSampleRight_apply R z a)
    hq hq' P t K hP ht.le hK d hSum (fun i ↦ (hSp i).1) (fun i ↦ (hSp i).2)
    (k := 2*k) (by omega) (by omega)
  have hA : 0≤A := by dsimp [A]; positivity
  have hPK : 0≤P*K^8 := mul_nonneg (zero_le_one.trans hP) (pow_nonneg (zero_le_one.trans hK) _)
  calc
    _ ≤ ∫⁻ p,ENNReal.ofReal A*ENNReal.ofReal (‖T p‖^(2*k)) ∂ν := by
      apply lintegral_mono
      intro p
      change ENNReal.ofReal (gaussianPinnedSampleWeight R z a k p) ≤ ENNReal.ofReal A*ENNReal.ofReal (‖T p‖^(2*k))
      rw [← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      unfold gaussianPinnedSampleWeight gaussianPinnedTraceWeight
      refine (mul_le_of_le_one_left (by positivity) (gaussianRowExpFactor_le_one _ _ _)).trans_eq ?_
      change (3*(W:ℝ)*‖T p‖^2)^k=A*‖T p‖^(2*k)
      rw [mul_pow,pow_mul]
    _ ≤ ENNReal.ofReal A*ENNReal.ofReal (P*K^8) := by
      rw [lintegral_const_mul _ hT]
      exact mul_le_mul_of_nonneg_left hMoment zero_le
    _ ≤ ENNReal.ofReal (pinnedWeightLocalityPrefactor W k C c) := by
      rw [← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      change A*(P*K^8) ≤ A*(144*(W:ℝ)^3*P+512*P^4*K^4)*(P*K^8)
      have hBand : 1≤(W:ℝ)^3*P := by
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW₁) hP
      have hFactor : 1≤144*(W:ℝ)^3*P+512*P^4*K^4 := by
        have hpp : 0≤512*P^4*K^4 := by positivity
        nlinarith only [hBand,hpp]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hFactor) hPK
    _ ≤ _ := ENNReal.ofReal_le_ofReal (pinnedWeightLocalityPrefactor_le_polynomial hW hk' C hc)

end NHBandPoisson
