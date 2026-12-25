module

public import NHBandPoisson.CrossoverBulkPhysicalRadialMoment
public import NHBandPoisson.CrossoverWishartTraceLimit

/-! The exact linear trace moment is finite on a tail of a moving bulk
sequence. It gives honest Bochner moments for the radial factor. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem lintegral_exp_crossoverBulkShiftedScalarFirstTrace_eq
    (a : ℂ) (ha : ‖a‖^2<1) {W : ℕ} (hW : 0<W) (s : ℝ)
    (hs : s*crossoverBulkPhysicalRadialWeight l (k+1) a<(W:ℝ)) :
    let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    (∫⁻ S : J[l]→M,ENNReal.ofReal (Real.exp (s*(crossoverBulkShiftedScalarFirstTrace a S).re)) ∂μ)=
      ENNReal.ofReal (Real.exp (crossoverWishartTraceLog (k+1) W (l+1)
        (s*crossoverBulkPhysicalRadialWeight l (k+1) a))) := by
  intro μ
  have hHerm : ∀ᵐ S ∂μ,∀ i,(S i).IsHermitian := by
    rw [ae_all_iff]
    intro i
    letI : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
      (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw W (k+1))
        ((continuous_id.const_smul ((W:ℝ)⁻¹)).measurable.aemeasurable)).mpr inferInstance
    letI : ∀ i : J[l],IsProbabilityMeasure
        ((fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1)) i) := fun _ ↦
      inferInstanceAs (IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)))
    exact (measurePreserving_eval (μ:=fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
      i).quasiMeasurePreserving.ae (ae_ginibreScaledWishartLaw_isHermitian (W:ℝ) W (k+1))
  calc
    _ = ∫⁻ S : J[l]→M,ENNReal.ofReal (Real.exp
          ((s*crossoverBulkPhysicalRadialWeight l (k+1) a)*ginibreWishartFieldCenteredTrace S)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hHerm] with S hS
      rw [crossoverBulkShiftedScalarFirstTrace_eq_radialWeight_mul a ha S hS,Complex.ofReal_re,mul_assoc]
    _ = _ := by
      simpa only [Fintype.card_fin] using
        lintegral_exp_ginibreWishartFieldCenteredTrace_eq (J:=J[l]) (Nat.succ_pos k) hW hs

theorem measurable_crossoverBulkShiftedScalarFirstTrace (a : ℂ) :
    Measurable (fun S : J[l]→M ↦ crossoverBulkShiftedScalarFirstTrace a S) := by
  unfold crossoverBulkShiftedScalarFirstTrace
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun i _ ↦ continuous_id.matrix_trace.measurable.comp
    ((measurable_pi_apply i).sub_const 1)

set_option maxHeartbeats 4200000 in
theorem eventually_integrable_and_tendsto_integral_exp_crossoverBulkShiftedScalarFirstTrace
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (s : ℝ) :
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    let f (n : ℕ) (S : J[l n]→M) := Real.exp (s*(crossoverBulkShiftedScalarFirstTrace (a n) S).re)
    (∀ᶠ n in atTop,Integrable (f n) (μ n)) ∧
      Tendsto (fun n ↦ ∫ S,f n S ∂μ n) atTop (𝓝 (Real.exp (τ*(k+1:ℝ)*(s*c₀)^2/2))) := by
  intro μ c₀ f
  have hMeas (n : ℕ) : Measurable (f n) :=
    (Complex.measurable_re.comp (measurable_crossoverBulkShiftedScalarFirstTrace (a n))).const_mul s |>.exp
  have hp (n : ℕ) (S : J[l n]→M) : 0≤f n S := Real.exp_nonneg _
  have hc : Tendsto (fun n ↦ s*crossoverBulkPhysicalRadialWeight (l n) (k+1) (a n)) atTop (𝓝 (s*c₀)) := by
    simpa only [c₀,Nat.cast_add,Nat.cast_one] using
      (tendsto_crossoverBulkPhysicalRadialWeight hδ hδ₁ (k+1) a a₀ ha hA hBulk l hl).const_mul s
  have hWr : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hCompare : ∀ᶠ n in atTop,s*crossoverBulkPhysicalRadialWeight (l n) (k+1) (a n)<(W n:ℝ) := by
    filter_upwards [hc.eventually_le_const (show s*c₀<s*c₀+1 by linarith),
      hWr.eventually_gt_atTop (s*c₀+1)] with n hn hm
    exact hn.trans_lt hm
  have hI : ∀ᶠ n in atTop,Integrable (f n) (μ n) := by
    filter_upwards [hBulk,hW.eventually_gt_atTop 0,hCompare] with n hn hWn hs
    refine ⟨(hMeas n).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (hp n))).mpr ?_⟩
    dsimp only [f]
    rw [lintegral_exp_crossoverBulkShiftedScalarFirstTrace_eq (k:=k) (a n) (by linarith) hWn s hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  have h := tendsto_toReal_lintegral_exp_crossoverBulkShiftedScalarFirstTrace
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hAspect s
  exact h.congr fun n ↦ (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (hp n)) (hMeas n).aestronglyMeasurable).symm

end NHBandPoisson
