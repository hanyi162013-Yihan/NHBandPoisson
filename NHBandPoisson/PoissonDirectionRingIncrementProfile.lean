module

public import NHBandPoisson.PoissonDirectionRingProfile
public import NHBandPoisson.RevisedRingIncrementExit

/-! Log increments for the marked counting integral. For large Wu, the
whole integral is small. In the remaining part the tilt costs a fixed power
of W, absorbed by increasing the exponent of the ordinary cube estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

open RevisedRing

theorem profile_increment_tail {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (K : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z∈bulk δ, ∀ i : Fin (k+1), ∀ u ∈ Ioo (0:ℝ) 1,
        (∫⁻ y in (incrementCube (k+1) (C*columnEta W))ᶜ,
          (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
            shareFactor W (tilt i (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
          ENNReal.ofReal ((W:ℝ)^(-(K:ℝ))) *
            ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k := by
  obtain ⟨_,_,h⟩ := profile_tail_control hδ hδ'
  obtain ⟨D,_,hD⟩ := h K
  obtain ⟨M,hM⟩ := exists_nat_gt (3*D)
  obtain ⟨C,hC,hExit⟩ := exists_tilted_increment_exit hδ hδ' (M+K)
  refine ⟨C,hC,?_⟩
  filter_upwards [hD,hExit,eventually_ge_atTop 1] with W hLarge hSmall hW m k hw hk hn z hz i u hu
  by_cases hu' : D*Real.log W ≤ u*W
  · exact hLarge m k hw hk hn z hz i u hu _ (measurableSet_incrementCube _ _).compl (.inr hu')
  have h1 : (1:ℝ) ≤ (W:ℝ) := by exact_mod_cast hW
  have hpos : 0 < (W:ℝ) := zero_lt_one.trans_le h1
  let b := ENNReal.ofReal ((W:ℝ)^M)
  have hle (y : RingIncrements (k+1)) : shareFactor W (tilt i (‖z‖^2)) u y ≤ b := by
    have hq : ‖z‖^2 ≤ 1-δ := hz
    refine (shareFactor_le hu y ((tilt_mem i (sq_nonneg ‖z‖) y).2.trans (by linarith))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hpos,Real.exp_le_exp]
    linarith only [not_le.mp hu',mul_le_mul_of_nonneg_right hM.le (Real.log_nonneg h1)]
  let F (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y
  have hf : Measurable F := (ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp).mul
    (measurable_ringProfileWeight m k z)
  refine (lintegral_mono fun y ↦ mul_le_mul' (le_refl (F y)) (hle y)).trans ?_
  rw [lintegral_mul_const _ hf]
  refine (mul_le_mul' (hSmall m k hw hk hn z hz) le_rfl).trans_eq ?_
  unfold b
  rw [mul_right_comm,← ENNReal.ofReal_mul (by positivity),pow_add,
    Real.rpow_neg hpos.le,Real.rpow_natCast,one_div]
  congr 2
  field_simp

end NHBandPoisson.DirectionRing

