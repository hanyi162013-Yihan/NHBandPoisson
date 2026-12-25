module

public import NHBandPoisson.OpenSpatialDecay
public import NHBandPoisson.OpenEndpointFixedWidthDecay

/-! Fixed-width spatial decay for arbitrary open-chain blocks. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

theorem gaussianDiagonalInverseBound_lt_top (W : ℕ) (p : ℝ) :
    gaussianDiagonalInverseBound W W p < ⊤ :=
  ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

theorem openResolventBlockStepCost_lt_top (W : ℕ) (p : ℝ) :
    openResolventBlockStepCost W p < ⊤ :=
  ENNReal.mul_lt_top (gaussianDiagonalInverseBound_lt_top W p) ENNReal.ofReal_lt_top

noncomputable def fixedWidthStepPrefactor (W : ℕ) (p C c : ℝ) : ℝ :=
  max 1 (max (gaussianDiagonalInverseBound W W p).toReal
    ((openResolventBlockStepCost W p).toReal*C*Real.exp c))

theorem fixedWidthStepPrefactor_pos (W : ℕ) (p C c : ℝ) :
    0 < fixedWidthStepPrefactor W p C c :=
  zero_lt_one.trans_le (le_max_left ..)

theorem fixedWidthStepPrefactor_diag (W : ℕ) (p C c : ℝ) :
    gaussianDiagonalInverseBound W W p ≤
      ENNReal.ofReal (fixedWidthStepPrefactor W p C c * Real.exp (-c*(↑(0 : ℕ) : ℝ))) := by
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
  rw [← ENNReal.ofReal_toReal (gaussianDiagonalInverseBound_lt_top W p).ne]
  exact ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))

theorem openResolventBlockStepCost_mul_fixedWidthEnvelope (W : ℕ) (p C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 ≤ c) {d e : ℕ} (he : e ≤ d+1) :
    openResolventBlockStepCost W p * ENNReal.ofReal (C * Real.exp (-c*d)) ≤
      ENNReal.ofReal (fixedWidthStepPrefactor W p C c * Real.exp (-c*e)) := by
  let S := openResolventBlockStepCost W p
  change S * ENNReal.ofReal (C * Real.exp (-c*d)) ≤ _
  have hS : S < ⊤ := openResolventBlockStepCost_lt_top W p
  rw [← ENNReal.ofReal_toReal hS.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have he' : (e : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast he
  have hE : Real.exp (-c*d) ≤ Real.exp c * Real.exp (-c*e) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left he' hc])
  calc
    _ ≤ S.toReal*(C*(Real.exp c * Real.exp (-c*e))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hC) ENNReal.toReal_nonneg
    _ = (S.toReal*C*Real.exp c) * Real.exp (-c*e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (Real.exp_nonneg _)

theorem openBoxResolventBlockMoment_spatialDecay_fixedWidth {W : ℕ} (hW : 0 < W)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧ ∃ C > 0, ∃ c > 0, ∀ z ∈ K, ∀ ℓ : ℕ, ∀ a b : Fin ℓ,
      boxResolventBlockMoment (openMatrixLaw W ℓ) a b z p ≤
        ENNReal.ofReal (C * Real.exp (-c * (openBlockDistance a b))) := by
  obtain ⟨p,hp,hp',C,hC,c,hc,hEnd⟩ := openEndpointMoment_spatialDecay_fixedWidth hW hK hK'
  let C₁ := fixedWidthStepPrefactor W p C c
  let C₂ := fixedWidthStepPrefactor W p C₁ c
  have hC₁ : 0 < C₁ := fixedWidthStepPrefactor_pos W p C c
  have hC₂ : 0 < C₂ := fixedWidthStepPrefactor_pos W p C₁ c
  have hp₁ : p < 1 := hp'.trans_lt (by norm_num)
  refine ⟨p,hp,hp',C₂,hC₂,c,hc,?_⟩
  intro z hz ℓ a b
  let E (d : ℕ) := ENNReal.ofReal (C * Real.exp (-c*d))
  let F (d : ℕ) := ENNReal.ofReal (C₁ * Real.exp (-c*d))
  let G (d : ℕ) := ENNReal.ofReal (C₂ * Real.exp (-c*d))
  have hFirst (r : ℕ) (j : Fin r) :
      boxResolventBlockMoment (openMatrixLaw W r) ⟨0,Nat.zero_lt_of_lt j.isLt⟩ j z p≤F j.val :=
    openBoxResolventBlockMoment_first_le_of_bounds hW z hp hp₁ E F (hEnd z hz)
      (fixedWidthStepPrefactor_diag W p C c)
      (fun _ ↦ openResolventBlockStepCost_mul_fixedWidthEnvelope W p C c hC.le hc.le le_rfl) j
  exact openBoxResolventBlockMoment_le_of_bounds hW z hp hp₁ F G hFirst
    (fixedWidthStepPrefactor_diag W p C₁ c)
    (fun _ ↦ openResolventBlockStepCost_mul_fixedWidthEnvelope W p C₁ c hC₁.le hc.le le_rfl) a b

end NHBandPoisson
