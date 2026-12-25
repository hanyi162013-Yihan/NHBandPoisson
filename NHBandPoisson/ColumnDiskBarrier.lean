module

public import NHBandPoisson.OriginExpectedDiskCount
public import NHBandPoisson.BoxMarkedRadialMass

/-! Appendix C.7. A comparison on annuli integrates the radial equation
without differentiating at zero. It also works for nonradial densities. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

/-- If a disk integral exceeds the threshold, the integrand must have
been positive somewhere since its last crossing. -/
theorem disk_primitive_barrier (g : ℂ → ℝ) (hg : Continuous g) (F : ℝ → ℝ)
    (hF : Continuous F) (hint : ∀ r : ℝ, 0 ≤ r → F r = ∫ z in ball (0 : ℂ) r, g z)
    {E R : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hsign : ∀ z : ℂ, ‖z‖ < R → E < F ‖z‖ → g z ≤ 0) : F R ≤ E := by
  by_contra! hbad
  let S := Icc 0 R ∩ F ⁻¹' Iic E
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hF)
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl,hR⟩,?_⟩
    change F 0 ≤ E
    simpa [hint 0 le_rfl] using hE
  obtain ⟨a,ha,hmax⟩ := hS.exists_isMaxOn ⟨0,h0⟩ continuousOn_id
  have ha₀ : 0 ≤ a := ha.1.1
  have haR : a ≤ R := ha.1.2
  have haE : F a ≤ E := ha.2
  have hA : IntegrableOn g (ball (0 : ℂ) R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsub : ball (0 : ℂ) a ⊆ ball 0 R := ball_subset_ball haR
  have hneg : (∫ z in ball (0 : ℂ) R \ ball 0 a, g z) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) (measurableSet_ball.diff measurableSet_ball),
      ae_restrict_of_ae (μ := (volume : Measure ℂ))
        (show ∀ᵐ z ∂(volume : Measure ℂ), z ∉ sphere (0 : ℂ) a by
          simpa only [ae_iff, not_not, ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) 0 a)]
      with z hz hza
    have hlt : ‖z‖ < R := by simpa using hz.1
    have hge : a ≤ ‖z‖ := le_of_not_gt fun h ↦ hz.2 (by simpa using h)
    apply hsign z hlt
    by_contra! h
    have hmem : ‖z‖ ∈ S := ⟨⟨norm_nonneg z,hlt.le⟩,h⟩
    have hle : ‖z‖ ≤ a := hmax hmem
    exact hza (by simpa [mem_sphere] using le_antisymm hle hge)
  rw [setIntegral_sdiff measurableSet_ball hA hsub, ← hint R hR, ← hint a ha₀] at hneg
  linarith

/-- Disk error in per-site probability relative to the circular law. -/
def columnDiskError (μ : Measure ℂ) (N r : ℝ) :=
  μ.real (ball (0 : ℂ) r) / N - r ^ 2

theorem columnDiskError_bound (d : ℂ → ℝ) (hd : Continuous d) (F : ℝ → ℝ)
    (hF : Continuous F) (hint : ∀ r : ℝ, 0 ≤ r → F r = ∫ z in ball (0 : ℂ) r, (d z - Real.pi⁻¹) / Real.pi)
    {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E)
    (he : ∀ z ∈ bulk δ, |d z - Real.pi⁻¹ + F ‖z‖ / (1 - ‖z‖ ^ 2)| ≤ E)
    (z : ℂ) (hz : z ∈ bulk δ) :
    |d z - Real.pi⁻¹| ≤ (1 + δ⁻¹) * E := by
  have hb (w : ℂ) (hw : ‖w‖ ≤ ‖z‖) : w ∈ bulk δ :=
    (pow_le_pow_left₀ (norm_nonneg w) hw 2).trans (show ‖z‖ ^ 2 ≤ 1 - δ from hz)
  have hq (w : ℂ) (hw : ‖w‖ ≤ ‖z‖) : δ ≤ 1 - ‖w‖ ^ 2 := by
    linarith only [show ‖w‖ ^ 2 ≤ 1 - δ from hb w hw]
  have hF' : |F ‖z‖| ≤ E := by
    apply abs_le.mpr
    constructor
    · rw [neg_le]
      apply disk_primitive_barrier (fun w ↦ -((d w - Real.pi⁻¹) / Real.pi))
        ((hd.sub continuous_const).div_const Real.pi).neg
        (-F) hF.neg (fun r hr ↦ by rw [Pi.neg_apply, hint r hr, integral_neg]) hE (norm_nonneg z)
      intro w hw h
      change E < -F ‖w‖ at h
      have hu : E ≤ -F ‖w‖ / (1 - ‖w‖ ^ 2) :=
        (le_div_iff₀ (hδ.trans_le (hq w hw.le))).mpr (by nlinarith [mul_nonneg hE (sq_nonneg ‖w‖)])
      rw [neg_div] at hu
      exact neg_nonpos.mpr (div_nonneg (by linarith only [hu,(abs_le.mp (he w (hb w hw.le))).1]) Real.pi_pos.le)
    · apply disk_primitive_barrier (fun w ↦ (d w - Real.pi⁻¹) / Real.pi)
        ((hd.sub continuous_const).div_const Real.pi)
        F hF hint hE (norm_nonneg z)
      intro w hw h
      have hu : E ≤ F ‖w‖ / (1 - ‖w‖ ^ 2) :=
        (le_div_iff₀ (hδ.trans_le (hq w hw.le))).mpr (by nlinarith [mul_nonneg hE (sq_nonneg ‖w‖)])
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hu,(abs_le.mp (he w (hb w hw.le))).2]) Real.pi_pos.le
  have hden := hq z le_rfl
  have hdiv : |F ‖z‖ / (1 - ‖z‖ ^ 2)| ≤ E / δ := by
    rw [abs_div, abs_of_pos (hδ.trans_le hden)]
    exact (div_le_div_of_nonneg_right hF' (hδ.trans_le hden).le).trans
      (div_le_div_of_nonneg_left hE hδ hden)
  have h := abs_sub_le (d z - Real.pi⁻¹) (-(F ‖z‖ / (1 - ‖z‖ ^ 2))) 0
  rw [sub_zero, sub_zero, sub_neg_eq_add, abs_neg] at h
  exact h.trans ((add_le_add (he z hz) hdiv).trans_eq (by ring))

end NHBandPoisson
