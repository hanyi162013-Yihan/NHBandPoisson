module

public import NHBandPoisson.RevisedRingIntegral

/-! Pass the integrated comparison from an almost-everywhere Kac–Rice
formula to every point of the closed bulk disk, including the origin. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ}

theorem continuous_marked (hW : 0 < W) (hn : 0 < n) :
    Continuous fun z ↦ (columnRingMarked W n z).toReal := by
  let ν := expectedSpectrum (matrixLaw W n)
  have hac : ν ≪ volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs h
    unfold ν
    rw [expectedSpectrum_matrixLaw_apply hW hn hs, Measure.restrict_eq_zero.mpr h]
    simp
  have ht : Continuous fun z : ℂ ↦ ν.real {w | ‖z‖ < ‖w‖} := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hs : ν (sphere 0 ‖z‖) = 0 := hac (Measure.addHaar_sphere volume _ _)
    have he : ∀ᵐ w ∂ν, w ∉ sphere 0 ‖z‖ := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using hs
    have h : Tendsto (fun y : ℂ ↦ ν {w | ‖y‖ < ‖w‖}) (𝓝 z)
        (𝓝 (ν {w | ‖z‖ < ‖w‖})) := by
      apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
        (measurableSet_lt measurable_const measurable_norm) (fun _ ↦
          measurableSet_lt measurable_const measurable_norm)
      filter_upwards [he] with w hw
      have hne : ‖w‖ ≠ ‖z‖ := by simpa [mem_sphere] using hw
      rcases hne.lt_or_gt with hlt|hgt
      · filter_upwards [(continuousAt_id.norm (a := z)).eventually (lt_mem_nhds hlt)] with y hy
        exact iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hlt.le)
      · filter_upwards [(continuousAt_id.norm (a := z)).eventually (gt_mem_nhds hgt)] with y hy
        exact iff_of_true hy hgt
    exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h
  simp only [columnRingMarked, ringMarkedDensity_one_eq_spectralTail hW hn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg Real.pi_pos.le)]
  exact continuous_const.mul (ht.div_const _)

/-- The remaining probabilistic input. All cutoffs and both Jacobian
insertions in the law have been fixed explicitly in terms of W and T. -/
def RingColumnTableLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : ℝ, 0 < A → ∃ T ≥ 0, ∃ H ≥ 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, ∀ [NeZero n], W ≤ n → (n:ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ))) →
      ∀ᵐ z : ℂ, z ∈ bulk δ → Nonempty (TableLaw W n z T H)

theorem ringColumnComparison_of_tableLaw (h : RingColumnTableLaw) : RingColumnComparison := by
  intro δ hδ hδ' A hA
  have hd : 0 < δ/2 := by positivity
  obtain ⟨T,hT,H,hH,hLaw⟩ := h (δ/2) hd (by linarith) A hA
  have hC := rateConstant_pos hd (show 0 < T+10 by linarith)
  refine ⟨comparisonConstant (δ/2) T H, by unfold comparisonConstant; positivity,?_⟩
  filter_upwards [large_eventually hd hT,hLaw] with W hw law n hn hsize z hz
  have hW := zero_lt_one.trans hw.width
  have hn' := hW.trans_le hn
  let _ : NeZero n := ⟨hn'.ne'⟩
  let s := {y : ℂ | y ∈ bulk (δ/2) → Nonempty (TableLaw W n y T H)}
  have hs : Dense s := Measure.dense_of_ae (law n hn hsize)
  have : (𝓝[s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs z)
  have hq : ‖z‖^2 ≤ 1-δ := hz
  have hrad : ContinuousAt (fun y : ℂ ↦ ‖y‖^2) z := continuousAt_id.norm.pow 2
  have hi : ContinuousAt (fun y ↦ |(finiteRingDensity W n y).toReal -
      (columnRingMarked W n y).toReal/(1-‖y‖^2)|) z :=
    ((continuous_finiteRingDensity_toReal hW hn').continuousAt.sub
      ((continuous_marked hW hn').continuousAt.div (continuousAt_const.sub hrad)
        (by dsimp; linarith))).abs
  apply le_of_tendsto (hi.continuousWithinAt (s := s))
  have hnear : ∀ᶠ y in 𝓝[s] z, ‖y‖^2 < 1-δ/2 :=
    (hrad.eventually (gt_mem_nhds (show ‖z‖^2 < 1-δ/2 by linarith))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear] with y hy hy'
  obtain ⟨L⟩ := (show y ∈ bulk (δ/2) → Nonempty (TableLaw W n y T H) from hy) hy'.le
  exact L.compare hw hd hT hH hn hy'.le

end NHBandPoisson.RevisedRing
