module

public import NHBandPoisson.CrossoverLogarithmicDiskIntegral

/-! A large-disk Palm mass asymptotic passes to the logarithmic
disk average in the center calibration. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_crossover_logarithmicDiskWeight_of_diskMassLimit
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] (hAtom : μ {0}=0)
    (hInt : ∀ R>0,Integrable (logarithmicDiskWeight R) μ)
    (A c : ℝ)
    (hBound : ∀ r>0,μ.real (ball (0:ℂ) r)≤A*r^2)
    (hLimit : Tendsto (fun r : ℝ ↦ μ.real (ball (0:ℂ) r)/r^2) atTop (𝓝 c)) :
    Tendsto (fun R : ℝ ↦ 2*(∫ z,logarithmicDiskWeight R z ∂μ)/R^2) atTop (𝓝 c) := by
  let f (r : ℝ) := μ.real (ball (0:ℂ) r)/r^2
  let F (R t : ℝ) := f (R*Real.exp (-t))*Real.exp (-2*t)
  have hExp : IntegrableOn (fun t : ℝ ↦ Real.exp (-2*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0
  have hMass : Measurable (fun r : ℝ ↦ μ.real (ball (0:ℂ) r)) := by
    apply Monotone.measurable
    intro r s hrs
    exact measureReal_mono (ball_subset_ball hrs)
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hF (R : ℝ) : Measurable (F R) := by
    have hf : Measurable f := hMass.div (measurable_id.pow_const 2)
    exact (hf.comp ((Real.measurable_exp.comp measurable_id.neg).const_mul R)).mul
      (Real.measurable_exp.comp (measurable_id.const_mul _))
  have hDom : ∀ᶠ R : ℝ in atTop,∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      ‖F R t‖≤A*Real.exp (-2*t) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    apply ae_of_all
    intro t
    let r := R*Real.exp (-t)
    have hr : 0<r := mul_pos hR (Real.exp_pos _)
    have hf₀ : 0≤f r := div_nonneg measureReal_nonneg (sq_nonneg _)
    have hf₁ : f r≤A := (div_le_iff₀ (sq_pos_of_pos hr)).mpr (hBound r hr)
    change ‖f r*Real.exp (-2*t)‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg hf₀ (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right hf₁ (Real.exp_nonneg _)
  have hPoint (t : ℝ) : Tendsto (fun R ↦ F R t) atTop (𝓝 (c*Real.exp (-2*t))) := by
    have hR : Tendsto (fun R : ℝ ↦ R*Real.exp (-t)) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos (Real.exp_pos _)).mpr tendsto_id
    exact (hLimit.comp hR).mul_const _
  have hAverage := tendsto_integral_filter_of_dominated_convergence (fun t ↦ A*Real.exp (-2*t))
    (Eventually.of_forall fun R ↦ (hF R).aestronglyMeasurable) hDom (hExp.const_mul A)
    (ae_of_all _ hPoint)
  have hNormalization : (∫ t in Ioi (0:ℝ),c*Real.exp (-2*t))=c/2 := by
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
    norm_num
    ring
  rw [hNormalization] at hAverage
  have hScaled := hAverage.const_mul (2:ℝ)
  have hC : 2*(c/2)=c := by ring
  rw [hC] at hScaled
  refine hScaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [(hInt R hR).integral_eq_integral_meas_lt (ae_of_all _ (logarithmicDiskWeight_nonneg R))]
  rw [mul_div_assoc,← integral_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change F R t=μ.real {z : ℂ | t<logarithmicDiskWeight R z}/R^2
  have hAtomReal : μ.real {0}=0 := by simp [Measure.real,hAtom]
  have hAtomFinite : μ {0}≠⊤ := by rw [hAtom]; exact ENNReal.zero_ne_top
  rw [logarithmicDiskWeight_superlevel hR ht,measureReal_sdiff_null hAtomReal hAtomFinite]
  change f (R*Real.exp (-t))*Real.exp (-2*t)=μ.real (ball (0:ℂ) (R*Real.exp (-t)))/R^2
  unfold f
  rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-t)= -2*t by norm_num]
  field_simp [hR.ne', (Real.exp_pos (-2*t)).ne']


theorem exists_crossover_palmDiskMass_bound_of_local_and_limit
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] (A c : ℝ)
    (hSmall : ∀ r,0<r → r≤1 → μ.real (ball (0:ℂ) r)≤A*r^2)
    (hLimit : Tendsto (fun r : ℝ ↦ μ.real (ball (0:ℂ) r)/r^2) atTop (𝓝 c)) :
    ∃ M≥(0:ℝ),∀ r>0,μ.real (ball (0:ℂ) r)≤M*r^2 := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hLimit.eventually (Iio_mem_nhds (lt_add_one c)))
  let R := max S 1
  let V := μ.real (ball (0:ℂ) R)
  let M := max A (max (c+1) V)
  have hV : 0≤V := measureReal_nonneg
  have hVM : V≤M := (le_max_right (c+1) V).trans (le_max_right A (max (c+1) V))
  have hM : 0≤M := hV.trans hVM
  refine ⟨M,hM,?_⟩
  intro r hr
  by_cases hBig : R≤r
  · have h := hS r ((le_max_left _ _).trans hBig)
    have h' : μ.real (ball (0:ℂ) r)/r^2<c+1 := h
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mp
    exact h'.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases hLocal : r≤1
    · exact (hSmall r hr hLocal).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hSmallR : r≤R := (lt_of_not_ge hBig).le
      have hOne : 1≤r^2 := by nlinarith [lt_of_not_ge hLocal]
      have hBallFinite : μ (ball (0:ℂ) R)≠⊤ := ((measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0:ℂ) R).measure_lt_top).ne
      have h : μ.real (ball (0:ℂ) r)≤V := measureReal_mono (ball_subset_ball hSmallR) hBallFinite
      refine (h.trans hVM).trans ?_
      exact le_mul_of_one_le_right hM hOne

end NHBandPoisson
