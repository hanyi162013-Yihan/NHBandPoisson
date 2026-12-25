module

public import NHBandPoisson.PoissonColumnOverlap
public import NHBandPoisson.PoissonPrefactorBound

/-! Section 7.1. A bounded statistic of the shifted matrix has a continuous
weighted expectation on the open spectral slice. Uniform estimates on disks
then hold at every point in the interior of the prescribed bulk. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W n : ℕ}

theorem poissonOpenMark_shift (X : BandMatrix W n) (z : ℂ) (i : Site W n) :
    poissonOpenMark X z i = poissonOpenMark (X-z • 1) 0 i := by
  exact congrArg ENNReal.toReal (probeRowWeight_shift i z X)

theorem poisson_open_disk_slice (hW : 0 < W) (hn : 0 < n) (j : Site W n)
    {F : BandMatrix W n → ℝ≥0∞} (hF : Measurable F)
    {G : OpenSpectralSample W n → ℝ≥0∞} (hG : Measurable G)
    (hEq : ∀ p, G p = F (p.1 - orderedEigenvalues p.1 p.2 • 1))
    (z : ℂ) (r : ℝ) :
    (∫⁻ w in ball z r, finiteOpenDensity W n w *
      ∫⁻ X, F (X-w • 1) ∂openPointwiseSpectralMatrixKernel j w) =
      ((W*n:ℕ):ℝ≥0∞)⁻¹ * ∫⁻ p in openSpectralDiskEvent z r, G p ∂openSpectralCountingLaw W n := by
  let H := (Prod.fst ⁻¹' ball z r).indicator (fun p : ℂ × BandMatrix W n ↦ F (p.2-p.1 • 1))
  have hH : Measurable H := (hF.comp
    (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable).indicator
      (measurable_fst measurableSet_ball)
  have h1 (w : ℂ) :
      finiteOpenDensity W n w * (∫⁻ X, H (w,X) ∂openPointwiseSpectralMatrixKernel j w) =
      (ball z r).indicator (fun u ↦ finiteOpenDensity W n u *
        ∫⁻ X, F (X-u • 1) ∂openPointwiseSpectralMatrixKernel j u) w := by
    by_cases hw : w ∈ ball z r <;> simp [H,Set.indicator,hw]
  have h2 (X : BandMatrix W n) (a : Fin (Fintype.card (Site W n))) :
      H (orderedEigenvalues X a,X) = (openSpectralDiskEvent z r).indicator G (X,a) := by
    unfold H
    by_cases hx : orderedEigenvalues X a ∈ ball z r
    · rw [indicator_of_mem (show (orderedEigenvalues X a,X) ∈ Prod.fst ⁻¹' ball z r from hx),
        indicator_of_mem (show (X,a) ∈ openSpectralDiskEvent z r from hx),hEq]
    · rw [indicator_of_notMem (show (orderedEigenvalues X a,X) ∉ Prod.fst ⁻¹' ball z r from hx),
        indicator_of_notMem (show (X,a) ∉ openSpectralDiskEvent z r from hx)]
  have h := lintegral_openPointwiseSpectralMatrixKernel hW hn j hH
  simp_rw [h1,h2] at h
  rw [lintegral_indicator measurableSet_ball] at h
  rw [lintegral_poissonSampleDisk z r hG]
  exact h.symm

theorem poisson_open_slice_le_of_disk (hW : 0 < W) (hn : 0 < n) (j : Site W n)
    {F : BandMatrix W n → ℝ≥0∞} (hF : Measurable F) (hBound : ∀ X, F X ≤ 1)
    {G : OpenSpectralSample W n → ℝ≥0∞} (hG : Measurable G)
    (hEq : ∀ p, G p = F (p.1 - orderedEigenvalues p.1 p.2 • 1))
    {δ δ' C : ℝ} (hδ : δ < δ') (hC : 0 ≤ C)
    (h : ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk δ →
      (∫⁻ p in openSpectralDiskEvent z r, G p ∂openSpectralCountingLaw W n) ≤
        ENNReal.ofReal (C*((W*n:ℕ):ℝ)) * volume (ball z r))
    {z : ℂ} (hz : z ∈ bulk δ') :
    finiteOpenDensity W n z * (∫⁻ X, F (X-z • 1) ∂openPointwiseSpectralMatrixKernel j z) ≤
      ENNReal.ofReal C := by
  let f (w : ℂ) := finiteOpenDensity W n w *
    ∫⁻ X, F (X-w • 1) ∂openPointwiseSpectralMatrixKernel j w
  have hf : Continuous f :=
    continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hn j hF hBound
  change f z ≤ _
  by_contra! hlt
  obtain ⟨t,ht,ht'⟩ := exists_between hlt
  have h₁ : ‖z‖^2 < 1-δ := lt_of_le_of_lt hz (by linarith only [hδ])
  have hs : IsOpen ({w : ℂ | ‖w‖^2 < 1-δ} ∩ f ⁻¹' Ioi t) :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).inter (hf.isOpen_preimage _ isOpen_Ioi)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hs z ⟨h₁,ht'⟩
  have hS : ball z r ⊆ bulk δ := fun w hw ↦ le_of_lt (show ‖w‖^2 < 1-δ from (hr' hw).1)
  have hx : t * volume (ball z r) ≤ ENNReal.ofReal C * volume (ball z r) := by
    calc
      _ = ∫⁻ _ in ball z r, t := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in ball z r, f w := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        exact le_of_lt (hr' hw).2
      _ ≤ _ := by
        unfold f
        rw [poisson_open_disk_slice hW hn j hF hG hEq]
        refine (mul_le_mul_right (h z r hr hS) _).trans_eq ?_
        rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_natCast,mul_comm (ENNReal.ofReal C),
          mul_assoc ((W*n:ℕ):ℝ≥0∞),ENNReal.inv_mul_cancel_left _ (ENNReal.natCast_ne_top _)]
        exact_mod_cast (Nat.mul_pos hW hn).ne'
  rw [complexVolume_ball_eq_ofReal z hr.le] at hx
  exact ht.not_ge ((ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi*r^2)).ne' ENNReal.ofReal_ne_top).mp hx)

end NHBandPoisson
