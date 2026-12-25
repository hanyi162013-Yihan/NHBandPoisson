module

public import NHBandPoisson.OpenFixedWidthDecay
public import NHBandPoisson.RingSpatialDecay

/-! Fixed-width spatial decay on the periodic Gaussian ring. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

theorem boxResolventBlockMoment_spatialDecay_fixedWidth {W : ℕ} (hW : 0 < W)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0,
      (∀ z ∈ K, ∀ ℓ : ℕ, ∀ a b : Fin ℓ, boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p ≤
        ENNReal.ofReal (C * Real.exp (-c * (openBlockDistance a b)))) ∧
      (∀ z ∈ K, ∀ m : ℕ, ∀ a b : Fin (m+3), boxResolventBlockMoment (matrixLaw W (m+3)) a b z p ≤
        ENNReal.ofReal (C * Real.exp (-c * (cyclicBlockDistance a b)))) := by
  obtain ⟨p,hp,hp',C,hC,c,hc,hOpen⟩ := openBoxResolventBlockMoment_spatialDecay_fixedWidth hW hK hK'
  let C₁ := fixedWidthStepPrefactor W p C c
  have hC₁ : 0 < C₁ := fixedWidthStepPrefactor_pos W p C c
  let C₂ := max C (4*C₁)
  have hC₂ : 0 < C₂ := hC.trans_le (le_max_left ..)
  refine ⟨p,hp,hp',C₂,hC₂,c,hc,?_,?_⟩
  · intro z hz ℓ a b
    exact (hOpen z hz ℓ a b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _)))
  · intro z hz m a b
    let E (d : ℕ) := ENNReal.ofReal (C * Real.exp (-c*d))
    let F (d : ℕ) := ENNReal.ofReal (C₁ * Real.exp (-c*d))
    let G (d : ℕ) := ENNReal.ofReal (C₂ * Real.exp (-c*d))
    apply ringBoxResolventBlockMoment_le_of_bounds hW z hp (by linarith) E F G (hOpen z hz) ?_ ?_ ?_ a b
    · refine (fixedWidthStepPrefactor_diag W p C c).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        ((show C₁≤4*C₁ by linarith).trans (le_max_right ..)) (Real.exp_nonneg _)
    · intro d e he
      exact openResolventBlockStepCost_mul_fixedWidthEnvelope W p C c hC.le hc.le he
    · intro d
      unfold F G
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_nonneg _))

end NHBandPoisson
