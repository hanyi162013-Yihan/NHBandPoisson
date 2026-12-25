module

public import NHBandPoisson.RevisedCoreEntryMomentColumn
public import NHBandPoisson.RevisedCoreMarkov

/-! Section 6.2. A uniform integrable tail for ordinary open-path
resolvent entries, valid for either orientation of the two sites. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem revisedCore_open_entry_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W:ℕ in atTop, ∀ n:ℕ, W≤n → n≤W^2 → ∀ w∈bulk δ,
    ∀ i j : Site W n,
      (∫⁻ X, ENNReal.ofReal (‖(shiftedBandMatrix X w)⁻¹ j i‖ ^ (3/2:ℝ))
        ∂openMatrixLaw W n) ≤
      ENNReal.ofReal (C*(W:ℝ)^(3/4:ℝ) * Real.exp (-(openBlockDistance i.1 j.1:ℝ)/(32*W))) := by
  obtain ⟨C,hC,h⟩ := revisedCore_open_block_moment hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W h n hn hn' w hw i j
  refine le_trans (lintegral_mono ?_) (h n hn hn' w hw i j.1)
  intro X
  let v := (shiftedBandMatrix X w)⁻¹.col i
  have hj : ‖v j‖^2 ≤ blockMass v j.1 :=
    Finset.single_le_sum (f:=fun a : Fin W ↦ ‖v (j.1,a)‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j.2)
  apply ENNReal.ofReal_le_ofReal
  change ‖v j‖ ^ (3/2:ℝ) ≤ _
  rw [show (3/2:ℝ) = ((2:ℕ):ℝ)*(3/4:ℝ) by norm_num,Real.rpow_natCast_mul (norm_nonneg _)]
  exact Real.rpow_le_rpow (sq_nonneg _) hj (by norm_num)

theorem revisedCore_open_entry_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W:ℕ in atTop, ∀ n:ℕ, W≤n → n≤W^2 → ∀ w∈bulk δ,
    ∀ i j : Site W n, ∀ t : ℝ, 1 ≤ t →
      openMatrixLaw W n {X | t ≤ ‖(shiftedBandMatrix X w)⁻¹ j i‖} ≤
        ENNReal.ofReal (C * (W:ℝ)^2 / t^(3/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := revisedCore_open_entry_moment hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with W h hW n hn hn' w hw i j t ht
  let F (X : BandMatrix W n) := ENNReal.ofReal (‖(shiftedBandMatrix X w)⁻¹ j i‖ ^ (3/2:ℝ))
  have hm : Measurable F := ((measurable_realRpow_const (3/2)).comp
    ((measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix w).measurable).eval_matrix
      (i:=j) (j:=i)).norm).ennreal_ofReal
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hle : (W:ℝ)^(3/4:ℝ) ≤ (W:ℝ)^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw' (by norm_num)
  have hmom : (∫⁻ X, F X ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C*(W:ℝ)^2) := by
    refine (h n hn hn' w hw i j).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans
      (mul_le_mul_of_nonneg_left hle hC.le)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)
  have ht' := zero_lt_one.trans_le ht
  refine (measure_mono ?_).trans (revisedCore_markov _ F hm.aemeasurable
    (by positivity : 0<t^(3/2:ℝ)) hmom)
  intro X hX
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht'.le hX (by norm_num : (0:ℝ)≤3/2))

end NHBandPoisson
