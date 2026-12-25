module

public import NHBandPoisson.CrossoverDiskCountSmoothing
public import NHBandPoisson.CrossoverStationaryPointwiseAverage

/-! Stationarity and local second moments give an invariant
square-integrable limit for normalized disk counts. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal CompactlySupported Topology

namespace NHBandPoisson

theorem tendsto_crossover_stationary_normalizedDiskCount
    {μ : Measure PlanarVagueMeasure} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hμ : ∀ a : ℂ,μ.map (PlanarVagueMeasure.translate a)=μ)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0)
    (hZ : MemLp (PlanarVagueMeasure.testIntegral f) 2 μ)
    (hCount : ∀ R : ℝ,MemLp (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)) 2 μ) :
    ∃ Y : Lp ℝ 2 μ,(∀ a,crossoverStationaryTranslation μ hμ a Y=Y) ∧
      Tendsto (fun R : ℝ ↦ (Real.pi*R^2)⁻¹ •
        (hCount R).toLp (fun p : PlanarVagueMeasure ↦ p.measure.real (closedBall (0:ℂ) R)))
        atTop (𝓝 Y) ∧ inner ℝ (hZ.toLp _) Y=‖Y‖^2 := by
  let K (R : ℝ) (p : PlanarVagueMeasure) := p.measure.real (closedBall (0:ℂ) R)
  let S (R : ℝ) (p : PlanarVagueMeasure) :=
    ∫ a in closedBall (0:ℂ) R,(p.translate a).testIntegral f
  let c (R : ℝ) := (Real.pi*R^2)⁻¹
  have hBounds (R : ℝ) (p : PlanarVagueMeasure) :
      K (R-r) p≤S R p ∧ S R p≤K (R+r) p :=
    crossover_smoothed_count_disk_bounds f hf hOne hr hSupport p
  have hS (R : ℝ) : MemLp (S R) 2 μ := by
    have hMs : Measurable (fun q : PlanarVagueMeasure × ℂ ↦ (q.1.translate q.2).testIntegral f) :=
      (PlanarVagueMeasure.continuous_testIntegral f).measurable.comp
        PlanarVagueMeasure.continuous_translate_joint.measurable
    have hMeas : Measurable (S R) :=
      (hMs.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (closedBall (0:ℂ) R))).measurable
    refine (hCount (R+r)).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (measureReal_nonneg.trans (hBounds R p).1)]
    exact (hBounds R p).2
  let A (R : ℝ) := c R • (hS R).toLp (S R)
  let C (R : ℝ) := c R • (hCount R).toLp (K R)
  let X := hZ.toLp (PlanarVagueMeasure.testIntegral f)
  obtain ⟨Y,hY,hT,hInner⟩ := tendsto_crossoverStationaryTranslation_diskAverage hμ X
  have hAT : Tendsto A atTop (𝓝 Y) := by
    refine hT.congr fun R ↦ ?_
    let volDisk := (volume : Measure ℂ).restrict (closedBall (0:ℂ) R)
    let _ : IsFiniteMeasure volDisk := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    exact congrArg (c R • ·)
      (integral_crossoverStationaryTranslation_eq_toLp volDisk hμ _ hZ (hS R))
  have hATShift (b : ℝ) :
      Tendsto (fun R : ℝ ↦ c R • (hS (R+b)).toLp (S (R+b))) atTop (𝓝 Y) :=
    tendsto_crossover_shiftedDiskCount_of_limit (fun R ↦ (hS R).toLp (S R)) Y hAT b
  let Lower (R : ℝ) := c R • (hS (R+(-r))).toLp (S (R+(-r)))
  let Upper (R : ℝ) := c R • (hS (R+r)).toLp (S (R+r))
  have hLo : Tendsto Lower atTop (𝓝 Y) := hATShift (-r)
  have hUp : Tendsto Upper atTop (𝓝 Y) := hATShift r
  have hAELower (R : ℝ) : ∀ᵐ p ∂μ,Lower R p≤C R p := by
    filter_upwards [Lp.coeFn_smul (c R) ((hS (R+(-r))).toLp (S (R+(-r)))),
      Lp.coeFn_smul (c R) ((hCount R).toLp (K R)),(hS (R+(-r))).coeFn_toLp,
      (hCount R).coeFn_toLp] with p h₁ h₂ h₃ h₄
    change (c R • (hS (R+(-r))).toLp (S (R+(-r)))) p≤
      (c R • (hCount R).toLp (K R)) p
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
    have h := (hBounds (R+(-r)) p).2
    simpa only [neg_add_cancel_right] using h
  have hAEUpper (R : ℝ) : ∀ᵐ p ∂μ,C R p≤Upper R p := by
    filter_upwards [Lp.coeFn_smul (c R) ((hCount R).toLp (K R)),
      Lp.coeFn_smul (c R) ((hS (R+r)).toLp (S (R+r))),(hCount R).coeFn_toLp,
      (hS (R+r)).coeFn_toLp] with p h₁ h₂ h₃ h₄
    change (c R • (hCount R).toLp (K R)) p≤(c R • (hS (R+r)).toLp (S (R+r))) p
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃,h₄,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
    have h := (hBounds (R+r) p).1
    simpa only [add_sub_cancel_right] using h
  have hNorm (R : ℝ) : ‖C R-Lower R‖≤‖Upper R-Lower R‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hAELower R,hAEUpper R,Lp.coeFn_sub (C R) (Lower R),
      Lp.coeFn_sub (Upper R) (Lower R)] with p hp hq h₁ h₂
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,
      Real.norm_of_nonneg (sub_nonneg.mpr hp),Real.norm_of_nonneg (sub_nonneg.mpr (hp.trans hq))]
    exact sub_le_sub_right hq _
  have hConst : Tendsto (fun _ : ℝ ↦ Y) atTop (𝓝 Y) := tendsto_const_nhds
  have hErr : Tendsto (fun R : ℝ ↦ ‖Upper R-Lower R‖+‖Lower R-Y‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,add_zero] using ((hUp.sub hLo).norm).add
      ((hLo.sub hConst).norm)
  have hD : Tendsto (fun R : ℝ ↦ C R-Y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun R ↦ ?_) hErr
    calc
      _ = ‖(C R-Lower R)+(Lower R-Y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hNorm R) le_rfl)
  refine ⟨Y,hY,?_,hInner⟩
  change Tendsto C atTop (𝓝 Y)
  simpa only [sub_add_cancel,zero_add] using hD.add hConst

end NHBandPoisson
