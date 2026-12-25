module

public import NHBandPoisson.CrossoverBulkPhysicalRadialIntegrability
public import NHBandPoisson.CrossoverCriticalRadialEnvelopeMoments

/-! The exact linear radial factor can be included in the fixed
exponential moment of the clipped Wishart energy. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 3500000 in
theorem exists_eventually_lintegral_exp_crossoverBulkRadialEnergy_le
    {δ τ A s : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0≤A) (hs : 0≤s) (k : ℕ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA₀ : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l r : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let W n := r n+1
    let μ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∃ B : ℝ≥0∞,B≠⊤ ∧ ∀ᶠ n in atTop,
      (∫⁻ S,ENNReal.ofReal (Real.exp (s*(crossoverBulkShiftedScalarFirstTrace (a n) S).re+
        A*ginibreWishartFieldClippedOperatorEnergy S)) ∂μ n)≤B := by
  intro W μ
  let β n := crossoverBulkPhysicalRadialWeight (l n) (k+1) (a n)
  let β₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
  have hβ : Tendsto β atTop (𝓝 β₀) := by
    simpa only [β,β₀,Nat.cast_add,Nat.cast_one] using
      tendsto_crossoverBulkPhysicalRadialWeight hδ hδ₁ (k+1) a a₀ ha hA₀ hBulk l hl
  let K := |β₀|+1
  have hK : 0≤K := by unfold K; positivity
  have hBound : ∀ᶠ n in atTop,|β n|≤K := hβ.abs.eventually_le_const (by unfold K; linarith)
  obtain ⟨W₀,B,hB,hMom⟩ := exists_lintegral_ginibreWishart_radial_envelope_le
    (k+1) (Nat.succ_pos _) (A:=s*K) (B:=A) (D:=τ+1) (mul_nonneg hs hK) hA
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  refine ⟨B,hB,?_⟩
  filter_upwards [hWidth.eventually_ge_atTop W₀,hRatio.eventually_le_const (show τ<τ+1 by linarith),
    hBound,hBulk] with n hWide hAspect hβₙ hBulkₙ
  let J := Fin (l n+1)
  let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  let η := ginibreScaledWishartLaw (W n) (W n) (k+1)
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
  have hDisk : ‖a n‖^2<1 := by linarith only [hBulkₙ,hδ]
  have hHerm : ∀ᵐ S ∂μ n,∀ i : J,(S i).IsHermitian :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : J ↦ η) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian (W n) (W n) (k+1))
  refine (lintegral_mono_ae (g:=fun S : J→M ↦ ENNReal.ofReal (Real.exp
    ((s*K)*|ginibreWishartFieldCenteredTrace S|+A*ginibreWishartFieldClippedOperatorEnergy S))) ?_).trans
    (hMom hWide (Nat.succ_pos _) (by simpa only [J,Fintype.card_fin,W] using hAspect))
  filter_upwards [hHerm] with S hS
  rw [crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul (k:=k) (a n) hDisk S hS,Complex.ofReal_re]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  change β n*ginibreWishartFieldCenteredTrace S≤K*|ginibreWishartFieldCenteredTrace S|
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hβₙ (abs_nonneg _)

end NHBandPoisson
