module

public import NHBandPoisson.RevisedCoreMeanEntry
public import NHBandPoisson.RevisedCoreEntryMoment
public import NHBandPoisson.RevisedCoreCrudeBound

/-! An integrable upper bound on the tail of the evaluation map at
arbitrarily large thresholds. It uses no direction regularity. The loss
in W will be absorbed by the exponentially small exceptional probability. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_crude_rescale {W t D : ℝ} (hw : 1 ≤ W) (ht : 0<t) (hD : 1≤D) :
    min 1 (D*W^8/(t/W^9)^(6/5:ℝ)) ≤ D*W^19/t^(6/5:ℝ) := by
  have hp := zero_lt_one.trans_le hw
  have hd := zero_lt_one.trans_le hD
  apply (min_le_right _ _).trans
  rw [Real.div_rpow ht.le (by positivity),div_div_eq_mul_div,← Real.rpow_natCast_mul hp.le,
    mul_assoc,← Real.rpow_natCast W 8,← Real.rpow_add hp,← Real.rpow_natCast W 19]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (by norm_num)) hd.le)
    (by positivity)

set_option maxHeartbeats 950000 in
theorem revisedCore_mean_crude_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ D ≥ 1, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n → n≤W^2 → ∀ hn : 2 ≤ n,
      ∀ w ∈ bulk δ, ∀ k : Fin n, ∀ j : Fin 2, ∀ t : ℝ, 0<t →
      openMatrixLaw W n {X | t < revisedCoreHS W (revisedCoreEndMap hn k w j X)} ≤
        ENNReal.ofReal (D*(W:ℝ)^19/t^(6/5:ℝ)) := by
  obtain ⟨C,hC,h⟩ := revisedCore_open_entry_tail hδ hδ'
  let D := 27+C
  have hD : 1≤D := by unfold D; linarith
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with W hW hw n hL hL' hn w hz k j t ht
  have h₁ : 1≤W := by omega
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast h₁
  have hwp : 0 < (W:ℝ) := zero_lt_one.trans_le hw'
  let μ := openMatrixLaw W n
  let x := t/(W:ℝ)^9
  have hx : 0 < x := by unfold x; positivity
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (revisedCore_crude_rescale hw' ht hD))
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  by_cases hx' : 1 ≤ x
  · let u := x^(1/5:ℝ)
    let v := x^(4/5:ℝ)
    have hu : 1 ≤ u := Real.one_le_rpow hx' (by norm_num)
    have hv : 1 ≤ v := Real.one_le_rpow hx' (by norm_num)
    have hprod : (W:ℝ)^9*u*v = t := by
      rw [mul_assoc,show u*v=x by unfold u v; rw [← Real.rpow_add hx]; norm_num]
      unfold x
      field_simp
    have hu' : u^6 = x^(6/5:ℝ) := by
      unfold u
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    have hv' : v^(3/2:ℝ) = x^(6/5:ℝ) := by
      unfold v
      rw [← Real.rpow_mul hx.le]
      norm_num
    let U := {X : BandMatrix W n | ∃ i j, u < ‖X i j‖}
    let V := {X : BandMatrix W n | ∃ i j, v ≤ ‖(shiftedBandMatrix X w)⁻¹ j i‖}
    have hU : μ U ≤ ENNReal.ofReal ((W:ℝ)^6*(27/u^6)) :=
      revisedCore_open_union μ hL' (P:=fun i j X ↦ u < ‖X i j‖)
        (fun i j ↦ revisedCore_open_gaussian_tail h₁ i j (zero_lt_one.trans_le hu))
    have hV : μ V ≤ ENNReal.ofReal ((W:ℝ)^6*(C*W^2/v^(3/2:ℝ))) :=
      revisedCore_open_union μ hL' (P:=fun i j X ↦ v ≤ ‖(shiftedBandMatrix X w)⁻¹ j i‖)
        (fun i j ↦ hW n hL hL' w hz i j v hv)
    refine (measure_mono_ae ?_).trans ((measure_union_le U V).trans ((add_le_add hU hV).trans ?_))
    · filter_upwards [ae_revisedCoreEndMap_crude hw hn hL' k w
        (le_trans hz (sub_le_self _ hδ.le)) j] with X hX hbad
      by_contra hno
      have hA : ∀ i j, ‖X i j‖ ≤ u := fun i j ↦ le_of_not_gt fun hh ↦ hno (.inl ⟨i,j,hh⟩)
      have hR (i : Site W n) (_ : revisedCoreEnd i.1) (l : RevisedCoreIndex W k) :
          ‖(shiftedBandMatrix X w)⁻¹ l.val i‖ ≤ v :=
        le_of_not_gt fun hh ↦ hno (.inr ⟨i,l.val,hh.le⟩)
      exact (not_lt_of_ge ((hX u v hu (zero_le_one.trans hv) hA hR).trans_eq hprod)) hbad
    · rw [hu',hv',← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ D*(W:ℝ)^8 / x^(6/5:ℝ)
      unfold D
      simp only [← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [pow_le_pow_right₀ hw' (by decide : 6≤8)]
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    change 1 ≤ D*(W:ℝ)^8 / x^(6/5:ℝ)
    rw [one_le_div (by positivity)]
    exact (Real.rpow_le_one hx.le (le_of_not_ge hx') (by norm_num)).trans
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hw'))


end NHBandPoisson

