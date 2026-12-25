module

public import NHBandPoisson.GinibreGramAngularRadialError

/-! The fixed small angular chart supplies uniform bounds for the
translated radial displacement and its prefactor. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 3700000 in
theorem exists_ginibreTranslatedSchur_supportBounds {qMax : ℝ} (hqMax : qMax<1)
    (k : ℕ) (hk : 0<k) :
    ∃ Θ>0,∀ {l n : ℕ},3≤l+1 → ∀ (z : Fin k→ℂ) (a : ℂ) {ρ θ : ℝ},
      (∀ j,‖z j‖≤1) → ‖a‖^2≤qMax → 0≤ρ → (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let J₀ := L*(W*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)
      let C := (ginibreWishartTiltMass W k n).toReal^(l+1)*Real.exp J₀
      ∀ (Y : Fin (l+1)→ComplexUnitary (Fin k)), Y ∉ ginibreAngularFieldFailure θ →
        (∀ j,‖ginibreRingRadialShift z Y j‖≤2) ∧
        ‖ginibreRingRadialReplacementPrefactor W n z Y‖≤C := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨Θ₁,hΘ₁,H₁⟩ := exists_ginibreRingRadialShift_chart hk (b:=1) zero_lt_one
  obtain ⟨Θ₂,hΘ₂,c,hc,H₂⟩ := exists_ginibreRingAngularChart_log_le (k:=k) hqMax
  let Θ := min Θ₁ Θ₂
  have hΘ : 0<Θ := lt_min hΘ₁ hΘ₂
  refine ⟨Θ,hΘ,?_⟩
  intro l n hL z a ρ θ hz ha hρ hNear hθ W L J₀ C Y hY
  have hNear₁ (i : Fin k) : ‖z i-a‖≤Θ₁ := ((hNear i).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hY' := ginibreAngularFieldFailure_compl_subset_ringAngularChart hΘ.le hθ hY
  have hY₁ := ginibreRingAngularChart_mono (min_le_left _ _) hY'
  have hY₂ := ginibreRingAngularChart_mono (min_le_right _ _) hY'
  have hA : ‖a‖≤1 := by nlinarith only [ha,hqMax,norm_nonneg a]
  have hShift := H₁ l hL Y a z hA hz hNear₁ (fun i ↦ (hY₁ i).1) (fun i ↦ (hY₁ i).2)
  constructor
  · intro i
    have hZ := norm_add_le (ginibreRingRadialShift z Y i-‖a‖^2 • (1:Matrix (Fin k) (Fin k) ℂ))
      (‖a‖^2 • (1:Matrix (Fin k) (Fin k) ℂ))
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_one,mul_one] at hZ
    exact hZ.trans ((add_le_add (hShift i).2 (ha.trans hqMax.le)).trans_eq (by norm_num))
  · have h := norm_ginibreRingRadialReplacementPrefactor_le n z Y a hρ hA hz
      (fun j ↦ (hNear j).trans (min_le_right _ _)) (H₂ l hL Y hY₂ _ (sq_nonneg _) ha)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hGap : 0≤∑ i,ginibreRingAngularGap Y i := by
      apply Finset.sum_nonneg
      intro i _
      rw [ginibreRingAngularGap_eq_energies]
      exact add_nonneg (ginibreAngularStepEnergy_nonneg _) (ginibreAngularStepEnergy_nonneg _)
    have hN : 0≤c*W*(∑ i,ginibreRingAngularGap Y i) :=
      mul_nonneg (mul_nonneg hc.le (by unfold W; positivity)) hGap
    change J₀-c*W*(∑ i,ginibreRingAngularGap Y i)≤J₀
    exact sub_le_self _ hN

end NHBandPoisson
