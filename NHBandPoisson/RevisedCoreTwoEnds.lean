module

public import NHBandPoisson.RevisedCorePartialShift

/-! Restore the two shifts in order. The first change is at the source,
where there is no exceptional direction. The exceptional direction at
the second change is then tested in the ordinary open law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n N : ℕ} {w : ℂ} {c t : ℝ}
local notation "E" => (Function.Embedding.refl (Site W n))
local notation "μ" => (openMatrixLaw W n)

theorem measurable_revisedCoreCompletion (W n : ℕ) (w : ℂ) :
    Measurable (revisedCoreCompletion (W:=W) (n:=n) w) :=
  (continuous_id.add continuous_const).measurable

theorem revisedCore_two_ends (hW : 4 ≤ W) (hn : 2 ≤ n) (hw : ‖w‖^2 ≤ 1)
    (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 ≤ t)
    (i : Site W n) (hi : revisedCoreEnd i.1) (k : Fin n)
    (S : Set (BandMatrix W n)) (hS : MeasurableSet S)
    (huse : RevisedCoreUsesRows {j | ¬ revisedCoreEnd j} S)
    (B : ℝ≥0∞)
    (hdir : ∀ a : Fin n, μ {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)} ≤ B) :
    μ (S ∩ revisedCoreCompletion w ⁻¹' revisedCoreEndEvent i k t) ≤
      (μ {X | shiftedBandMatrix X w ∈ revisedCoreEndEvent i k
          (revisedCoreLoss N c*(revisedCoreLoss N c*t))} + B) + 4 * revisedCorePrice N * μ S := by
  have hW' : 0 < W := by omega
  obtain ⟨a,ha,he⟩ := revisedCore_other_end hn i hi
  let U := {X | 1-c < directionEnergy w (revisedCoreOpenWindow i a w X)}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    ((measurable_directionEnergy w).comp (measurable_directionColumn E i a w))
  have huse' (j : Fin n) (hj : revisedCoreEnd j) : RevisedCoreUsesRows {j}ᶜ S := by
    apply huse.mono
    rintro x hx (rfl : x = j)
    exact hx hj
  have hp := ae_revisedCorePartialShift hW' i a w
  have hd := hp.mono fun _ h ↦ h.1
  have h₀ := revisedCore_refresh_compare hW hw hN hc hc' ht i i.1 k
    (revisedCoreCompletion w) (revisedCorePartialShift a w)
    (measurable_revisedCoreCompletion W n w) (measurable_revisedCorePartialShift a w)
    (ae_revisedCoreCompletion_det hW' w) hd (hp.mono fun _ h ↦ h.2)
    (revisedCore_first_refresh i a ha he w) (revisedCore_first_shift i a ha w)
    S ∅ hS MeasurableSet.empty (huse' _ hi) (fun _ _ ↦ Or.inl rfl)
  rw [measure_empty,add_zero] at h₀
  have h₁ := revisedCore_refresh_compare hW hw hN hc hc'
    (mul_nonneg (revisedCoreLoss_pos hN hc).le ht) i a k
    (revisedCorePartialShift a w) (fun X ↦ shiftedBandMatrix X w)
    (measurable_revisedCorePartialShift a w) (continuous_shiftedBandMatrix w).measurable hd
    (ae_open_shiftedBandMatrix_det_ne_zero hW' w)
    ((directionReference_open hW' i a w).mono fun _ h ↦ ⟨h.1,h.2.2⟩)
    (revisedCore_second_refresh a w) (revisedCore_second_shift a w)
    S U hS hU (huse' a ((he a).mpr (Or.inr rfl))) (fun _ h ↦ Or.inr (le_of_not_gt h))
  refine h₀.trans ((add_le_add_left h₁ _).trans ?_)
  rw [add_assoc]
  refine add_le_add (add_le_add (measure_mono inter_subset_right) (hdir a)) ?_
  exact le_of_eq (by ring)

end NHBandPoisson
