module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A planar cutoff of radius r has an L² derivative bound independent
of r. Its product with an L² function therefore vanishes in L¹ as r tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_crossoverArc_integral_ball_zero {f : ℂ→ℝ} (hf : Integrable f) (c : ℂ) :
    Tendsto (fun r : ℝ ↦ ∫ z in ball c (2*r),f z) (𝓝 0) (𝓝 0) := by
  let E (r : ℝ) := ball c (2*r)
  let F (r : ℝ) := (E r).indicator f
  have hMeas (r : ℝ) : MeasurableSet (E r) := measurableSet_ball
  have he (r : ℝ) : (∫ z in E r,f z)=(∫ z,F r z) := (integral_indicator (hMeas r)).symm
  change Tendsto (fun r : ℝ ↦ ∫ z in E r,f z) (𝓝 0) (𝓝 0)
  rw [show (fun r : ℝ ↦ ∫ z in E r,f z)=(fun r : ℝ ↦ ∫ z,F r z) from funext he]
  have hT : Tendsto (fun r : ℝ ↦ ∫ z,F r z) (𝓝 0) (𝓝 (∫ _z : ℂ,(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    · exact Eventually.of_forall fun r ↦ hf.aestronglyMeasurable.indicator (hMeas r)
    · exact Eventually.of_forall fun r ↦ ae_of_all _ fun z ↦ by
        by_cases hz : z∈E r <;> simp [F,hz]
    · exact hf.norm
    · filter_upwards [Measure.ae_ne (volume : Measure ℂ) c] with z hz
      have hR : Tendsto (fun r : ℝ ↦ 2*r) (𝓝 0) (𝓝 (0:ℝ)) := by
        have hid : Tendsto (id : ℝ→ℝ) (𝓝 0) (𝓝 0) := tendsto_id
        simpa only [mul_zero,id_eq] using hid.const_mul 2
      have hSmall := hR.eventually_lt_const (dist_pos.mpr hz)
      apply tendsto_const_nhds.congr'
      filter_upwards [hSmall] with r hr
      exact (indicator_of_notMem (show z∉E r from fun h ↦ (mem_ball.mp h).not_ge hr.le) _).symm
  simpa only [integral_zero] using hT

theorem integrableOn_crossoverArc_norm_ball_of_memLp_two {f : ℂ→ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) (c : ℂ) (r : ℝ) :
    IntegrableOn (fun z ↦ ‖f z‖) (ball c r) := by
  let μ := (volume : Measure ℂ).restrict (ball c r)
  let : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume : Measure ℂ).restrict (ball c r) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall c r).measure_lt_top
  have h : MemLp (fun z ↦ ‖f z‖) 2 μ := hf.norm.restrict _
  exact h.integrable (by norm_num)

theorem div_integral_crossoverArc_norm_ball_le {f : ℂ→ℂ} (hf : MemLp f 2 (volume : Measure ℂ))
    (c : ℂ) {r : ℝ} (hr : 0<r) :
    (∫ z in ball c (2*r),‖f z‖)/r≤
      2*Real.sqrt Real.pi*Real.sqrt (∫ z in ball c (2*r),‖f z‖^2) := by
  let μ := (volume : Measure ℂ).restrict (ball c (2*r))
  let : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume : Measure ℂ).restrict (ball c (2*r)) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall c (2*r)).measure_lt_top
  have h : MemLp (fun z ↦ ‖f z‖) 2 μ := hf.norm.restrict _
  have hCS := integral_mul_norm_le_sqrt_integral_sq h (memLp_const (1:ℝ))
  simp only [Real.norm_of_nonneg (norm_nonneg _),norm_one,mul_one,one_pow,integral_const,smul_eq_mul,
    mul_one] at hCS
  have hVol : μ.real univ=Real.pi*(2*r)^2 := by
    unfold μ
    rw [Measure.real,Measure.restrict_apply_univ,Complex.volume_ball,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0≤2*r),ENNReal.coe_toReal,
      NNReal.coe_real_pi]
    ring
  rw [hVol,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)] at hCS
  apply (div_le_iff₀ hr).mpr
  exact hCS.trans_eq (by ring)

theorem integrable_and_tendsto_crossoverArc_cutoff_error {f : ℂ→ℂ}
    (hf : MemLp f 2 (volume : Measure ℂ)) (c : ℂ) {C : ℝ} (hC : 0≤C)
    {r : ℕ→ℝ} (hr : ∀ n,0<r n) (hr₀ : Tendsto r atTop (𝓝 0))
    {G : ℕ→ℂ→ℂ} (hG : ∀ n,AEStronglyMeasurable (G n) (volume : Measure ℂ))
    (hOutside : ∀ n z,z∉ball c (2*r n) → G n z=0)
    (hInside : ∀ n z,z∈ball c (2*r n) → ‖G n z‖≤(C/r n)*‖f z‖) :
    (∀ n,Integrable (G n)) ∧ Tendsto (fun n ↦ ∫ z,G n z) atTop (𝓝 0) := by
  have hI (n : ℕ) : Integrable (G n) := by
    apply (integrableOn_iff_integrable_of_support_subset (s:=ball c (2*r n)) (fun z hz ↦
      by_contra fun h ↦ hz (hOutside n z h))).mp
    refine ((integrableOn_crossoverArc_norm_ball_of_memLp_two hf c _).const_mul (C/r n)).mono'
      (hG n).restrict ?_
    exact (ae_restrict_mem measurableSet_ball).mono (hInside n)
  refine ⟨hI,?_⟩
  have hSq : Integrable (fun z ↦ ‖f z‖^2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hT := (tendsto_crossoverArc_integral_ball_zero hSq c).comp hr₀
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hT
  have hLim : Tendsto (fun n ↦ (C*(2*Real.sqrt Real.pi))*
      Real.sqrt (∫ z in ball c (2*r n),‖f z‖^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using hSqrt.const_mul (C*(2*Real.sqrt Real.pi))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hLim
  calc
    ‖∫ z,G n z‖ ≤ ∫ z,‖G n z‖ := norm_integral_le_integral_norm _
    _ = ∫ z in ball c (2*r n),‖G n z‖ := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro z hz
      rw [hOutside n z hz,norm_zero]
    _ ≤ ∫ z in ball c (2*r n),(C/r n)*‖f z‖ :=
      integral_mono_ae (hI n).norm.integrableOn
        ((integrableOn_crossoverArc_norm_ball_of_memLp_two hf c _).const_mul _)
        ((ae_restrict_mem measurableSet_ball).mono (hInside n))
    _ = C*((∫ z in ball c (2*r n),‖f z‖)/r n) := by rw [integral_const_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (div_integral_crossoverArc_norm_ball_le hf c (hr n)) hC).trans_eq
      (by ring)

end NHBandPoisson
