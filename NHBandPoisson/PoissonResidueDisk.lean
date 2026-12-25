module

public import NHBandPoisson.DiskRadialMeans
public import NHBandPoisson.ResidueProjector

/-! Section 7.3, Step 6. A pole in a vector-valued column is detected
by the area integral of its norm. We integrate over the punctured disk
and keep a lower integral, so no integrability assumption at the pole is needed. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Real
open scoped ENNReal Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem poisson_residue_le_circleAverage {F : ℂ→E} {v : E} {ρ r : ℝ}
    (hr : 0<r) (hrρ : r<ρ)
    (hd : ∀ z : ℂ,0<‖z‖ → ‖z‖<ρ → DifferentiableAt ℂ F z)
    (hv : Tendsto (fun z : ℂ ↦ z • F z) (𝓝[≠] 0) (𝓝 v)) :
    ‖v‖≤r*circleAverage (fun z ↦ ‖F z‖) 0 r := by
  let G (z : ℂ) := z • F z
  have hD (z : ℂ) (hz : z∈closedBall (0:ℂ) r \ {(0:ℂ)}) : DifferentiableAt ℂ G z := by
    have hz₀ : z≠0 := hz.2
    have hz₁ : ‖z‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    exact differentiableAt_id.smul (hd z (norm_pos_iff.mpr hz₀) (hz₁.trans_lt hrρ))
  have hAvg : circleAverage G 0 r=v := by
    rw [circleAverage_eq_circleIntegral hr.ne',
      Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
        hr (countable_empty : (∅ : Set ℂ).Countable)
        (fun z hz ↦ (hD z hz).continuousAt.continuousWithinAt)
        (fun z hz ↦ hD z ⟨ball_subset_closedBall hz.1.1,hz.1.2⟩) hv]
    exact inv_smul_smul₀ (by simp [Real.pi_ne_zero,Complex.I_ne_zero]) _
  have he : circleAverage (fun z ↦ ‖G z‖) 0 r =
      circleAverage (fun z ↦ r • ‖F z‖) 0 r := by
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_pos hr] using hz
    simp only [G,norm_smul,hn,smul_eq_mul]
  calc
    ‖v‖ = ‖circleAverage G 0 r‖ := by rw [hAvg]
    _ ≤ circleAverage (fun z ↦ ‖G z‖) 0 r := norm_circleAverage_le_circleAverage_norm
    _ = _ := by rw [he,circleAverage_fun_smul,smul_eq_mul]

set_option maxHeartbeats 1500000 in
theorem poisson_residue_disk_lower {F : ℂ→E} {v : E} {ρ : ℝ} (hρ : 0<ρ)
    (hm : Measurable (fun z ↦ ‖F z‖))
    (hd : ∀ z : ℂ,0<‖z‖ → ‖z‖<ρ → DifferentiableAt ℂ F z)
    (hv : Tendsto (fun z : ℂ ↦ z • F z) (𝓝[≠] 0) (𝓝 v)) :
    ENNReal.ofReal (2*π*ρ*‖v‖) ≤ ∫⁻ z in ball (0:ℂ) ρ,ENNReal.ofReal ‖F z‖ := by
  let U := Ioo (0:ℝ) ρ
  let V := Ioo (-π) π
  let S := ball (0:ℂ) ρ
  let g (z : ℂ) := ‖F z‖
  let G := S.indicator (fun z ↦ ENNReal.ofReal (g z))
  let H (p : ℝ×ℝ) := ENNReal.ofReal p.1*G (Complex.polarCoord.symm p)
  have hG : Measurable G := hm.ennreal_ofReal.indicator measurableSet_ball
  have hPc : Continuous Complex.polarCoord.symm := by
    simp only [show Complex.polarCoord.symm = fun p : ℝ×ℝ ↦
      (p.1:ℂ)*(Complex.ofReal (Real.cos p.2)+Complex.ofReal (Real.sin p.2)*Complex.I) from
      funext Complex.polarCoord_symm_apply]
    fun_prop
  have hH : Measurable H := measurable_fst.ennreal_ofReal.mul (hG.comp hPc.measurable)
  have hsub : U ×ˢ V ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact fun p hp ↦ ⟨hp.1.1,hp.2⟩
  have hray (r : ℝ) (hr : r∈U) : ENNReal.ofReal (2*π*‖v‖)≤∫⁻ t in V,H (r,t) := by
    have hcont : ContinuousOn g (sphere (0:ℂ) r) := by
      intro z hz
      have hnorm : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
      exact (hd z (hnorm.symm ▸ hr.1) (hnorm.symm ▸ hr.2)).continuousAt.norm.continuousWithinAt
    have hi : IntegrableOn (fun t ↦ g (circleMap 0 r t)) V := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
      have hper : Function.Periodic (fun t ↦ g (circleMap 0 r t)) (2*π) :=
        (periodic_circleMap 0 r).comp g
      exact hper.intervalIntegrable₀ Real.two_pi_pos.ne' (hcont.circleIntegrable hr.1.le) _ _
    have he (t : ℝ) : H (r,t)=ENNReal.ofReal r*ENNReal.ofReal (g (circleMap 0 r t)) := by
      have hw : Complex.polarCoord.symm (r,t)∈S := by
        simpa only [S,mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hr.1] using hr.2
      unfold H G
      rw [indicator_of_mem hw,polarCoord_symm_eq_circleMap]
    simp_rw [he]
    have hm' : Measurable (fun t ↦ ENNReal.ofReal (g (circleMap 0 r t))) :=
      (hm.comp (continuous_circleMap 0 r).measurable).ennreal_ofReal
    rw [lintegral_const_mul _ hm',
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ norm_nonneg _),
      integral_circleMap_Ioo,← ENNReal.ofReal_mul hr.1.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2*π*(r*circleAverage g 0 r) :=
        mul_le_mul_of_nonneg_left (poisson_residue_le_circleAverage hr.1 hr.2 hd hv) Real.two_pi_pos.le
      _ = _ := by ring
  rw [← lintegral_indicator measurableSet_ball,← Complex.lintegral_comp_polarCoord_symm]
  change _ ≤ ∫⁻ p in Complex.polarCoord.target,H p
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod _ hH.aemeasurable]
  have hle : ∀ᵐ r ∂(volume.restrict U),ENNReal.ofReal (2*π*‖v‖)≤∫⁻ t in V,H (r,t) :=
    (ae_restrict_mem measurableSet_Ioo).mono hray
  refine le_trans ?_ (lintegral_mono_ae hle)
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end NHBandPoisson
