module

public import NHBandPoisson.CrossoverInvariantAverage
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Group.Integral

/-! Disk averages of a continuous translation representation converge
in Hilbert norm to an invariant vector. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem complexDisk_volume_real (a : ℂ) {R : ℝ} (hR : 0≤R) :
    (volume : Measure ℂ).real (closedBall a R)=Real.pi*R^2 := by
  rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR]
  change R^2*(NNReal.pi:ℝ)=Real.pi*R^2
  rw [NNReal.coe_real_pi,mul_comm]

omit [CompleteSpace E] in
private theorem norm_setIntegral_closedBall_sub_le {f : ℂ→E} (hf : Continuous f)
    {c : ℝ} (hBound : ∀ z,‖f z‖≤c) (a : ℂ) {R : ℝ} (hR : ‖a‖≤R) :
    ‖(∫ z in closedBall a R,f z)-(∫ z in closedBall (0:ℂ) R,f z)‖≤
      2*((Real.pi*(R+‖a‖)^2-Real.pi*(R-‖a‖)^2)*c) := by
  let S := closedBall (0:ℂ) (R-‖a‖)
  let T := closedBall (0:ℂ) (R+‖a‖)
  have hST : S⊆T := closedBall_subset_closedBall (by linarith [norm_nonneg a])
  have hInner (b : ℂ) (hb : ‖b‖≤‖a‖) : S⊆closedBall b R :=
    closedBall_subset_closedBall' (by rw [dist_zero_left]; linarith)
  have hOuter (b : ℂ) (hb : ‖b‖≤‖a‖) : closedBall b R⊆T :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hc : 0≤c := (norm_nonneg (f 0)).trans (hBound 0)
  have hT : volume T≠⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hFrame (b : ℂ) (hb : ‖b‖≤‖a‖) :
      ‖(∫ z in closedBall b R,f z)-(∫ z in S,f z)‖≤
        (Real.pi*(R+‖a‖)^2-Real.pi*(R-‖a‖)^2)*c := by
    have hSub : closedBall b R \ S⊆T \ S := fun z hz ↦ ⟨hOuter b hb hz.1,hz.2⟩
    rw [← setIntegral_sdiff isClosed_closedBall.measurableSet
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (hInner b hb)]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono (hSub.trans sdiff_subset)).trans_lt
      hT.lt_top) (fun z _ ↦ hBound z)).trans ?_
    rw [mul_comm c]
    apply mul_le_mul_of_nonneg_right _ hc
    refine (measureReal_mono hSub ((measure_mono sdiff_subset).trans_lt hT.lt_top).ne).trans_eq ?_
    rw [measureReal_sdiff hST isClosed_closedBall.measurableSet hT,
      complexDisk_volume_real 0 (by linarith [norm_nonneg a]),complexDisk_volume_real 0 (sub_nonneg.mpr hR)]
  have h₁ := hFrame a le_rfl
  have h₂ := hFrame 0 (by simp)
  have hDiff : (∫ z in closedBall a R,f z)-(∫ z in closedBall (0:ℂ) R,f z)=
      ((∫ z in closedBall a R,f z)-(∫ z in S,f z))-
        ((∫ z in closedBall (0:ℂ) R,f z)-(∫ z in S,f z)) := by abel
  rw [hDiff]
  exact (norm_sub_le _ _).trans (by linarith)

omit [CompleteSpace E] in
private theorem integral_closedBall_translate (f : ℂ→E) (a : ℂ) (R : ℝ) :
    (∫ z in closedBall (0:ℂ) R,f (z+a))=∫ z in closedBall a R,f z := by
  let e := MeasurableEquiv.addRight a
  have hImage : e '' closedBall 0 R=closedBall a R := by
    ext z
    change (∃ x∈closedBall (0:ℂ) R,x+a=z) ↔ z∈closedBall a R
    simp only [mem_closedBall,dist_eq_norm,sub_zero]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro hz
      exact ⟨z-a,hz,sub_add_cancel _ _⟩
  rw [← hImage]
  exact ((measurePreserving_add_right (volume : Measure ℂ) a).setIntegral_image_emb
    e.measurableEmbedding f (closedBall 0 R)).symm

/-- The normalized area average for a strongly continuous translation action. -/
def crossoverDiskTranslationAverage (U : ℂ→E→L[ℝ] E)
    (hU : ∀ a,‖U a‖≤1) (hContinuous : ∀ x,Continuous (fun a ↦ U a x)) (R : ℝ) :
      E→L[ℝ] E :=
  if hR : 0<R then
    LinearMap.mkContinuous
      { toFun := fun x ↦ (Real.pi*R^2)⁻¹ • ∫ z in closedBall (0:ℂ) R,U z x
        map_add' := by
          intro x y
          have hi (v : E) : IntegrableOn (fun z ↦ U z v) (closedBall (0:ℂ) R) :=
            (hContinuous v).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
          simp_rw [map_add,integral_add (hi x) (hi y),smul_add]
        map_smul' := fun r x ↦ by
          simp only [map_smul,integral_smul,RingHom.id_apply,smul_comm r] }
      1 (fun x ↦ by
        change ‖(Real.pi*R^2)⁻¹ • ∫ z in closedBall (0:ℂ) R,U z x‖≤1*‖x‖
        have hNorm := norm_setIntegral_le_of_norm_le_const
          ((isCompact_closedBall (0:ℂ) R).measure_lt_top (μ:=volume))
          (fun z _ ↦ (U z).le_of_opNorm_le (hU z) x)
        simp only [one_mul] at hNorm
        rw [norm_smul,Real.norm_of_nonneg (by positivity),one_mul]
        refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq ?_
        rw [complexDisk_volume_real _ hR.le,mul_comm ‖x‖,← mul_assoc,
          inv_mul_cancel₀ (by positivity),one_mul])
  else 1

omit [CompleteSpace E] in
theorem crossoverDiskTranslationAverage_apply_of_pos (U : ℂ→E→L[ℝ] E)
    (hU : ∀ a,‖U a‖≤1) (hContinuous : ∀ x,Continuous (fun a ↦ U a x))
    {R : ℝ} (hR : 0<R) (x : E) :
    crossoverDiskTranslationAverage U hU hContinuous R x=
      (Real.pi*R^2)⁻¹ • ∫ z in closedBall (0:ℂ) R,U z x := by
  rw [crossoverDiskTranslationAverage,dite_eq_left hR]
  rfl

theorem tendsto_crossoverDiskTranslationAverage (U : ℂ→E→L[ℝ] E)
    (hU : ∀ a,‖U a‖≤1) (hContinuous : ∀ x,Continuous (fun a ↦ U a x))
    (hAction : ∀ a b x,U a (U b x)=U (a+b) x) (x : E) :
    ∃ y : E,(∀ a,U a y=y) ∧
      Tendsto (fun R ↦ (Real.pi*R^2)⁻¹ • ∫ z in closedBall (0:ℂ) R,U z x)
        atTop (𝓝 y) ∧ inner ℝ x y=‖y‖^2 := by
  let A := crossoverDiskTranslationAverage U hU hContinuous
  have hA (R : ℝ) : ‖A R‖≤1 := by
    unfold A crossoverDiskTranslationAverage
    split_ifs
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · exact ContinuousLinearMap.norm_id_le
  have hDiff (a : ℂ) (v : E) : Tendsto (fun R ↦ A R (U a v-v)) atTop (𝓝 0) := by
    have hSmall : Tendsto (fun R : ℝ ↦ (8*‖a‖*‖v‖)*R⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0)).const_mul
        (8*‖a‖*‖v‖)
    refine squeeze_zero_norm' ?_ hSmall
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ‖a‖] with R hR ha
    have hi (w : E) : IntegrableOn (fun z ↦ U z w) (closedBall (0:ℂ) R) :=
      (hContinuous w).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [crossoverDiskTranslationAverage_apply_of_pos U hU hContinuous hR]
    simp_rw [map_sub]
    rw [integral_sub (hi (U a v)) (hi v)]
    simp_rw [hAction]
    rw [integral_closedBall_translate (fun z ↦ U z v) a R, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (norm_setIntegral_closedBall_sub_le (hContinuous v)
        (fun z ↦ (U z).le_of_opNorm_le (hU z) v) a ha) (by positivity)).trans_eq ?_
    field_simp [Real.pi_pos.ne',hR.ne']
    ring
  have hFix (y : E) (hy : ∀ a,U a y=y) (R : ℝ) : A R y=y := by
    by_cases hR : 0<R
    · rw [crossoverDiskTranslationAverage_apply_of_pos U hU hContinuous hR]
      simp_rw [hy]
      rw [setIntegral_const,complexDisk_volume_real _ hR.le,smul_smul,
        inv_mul_cancel₀ (by positivity),one_smul]
    · change crossoverDiskTranslationAverage U hU hContinuous R y=y
      rw [crossoverDiskTranslationAverage,dite_eq_right hR]
      rfl
  obtain ⟨y,hy,hLimit,hInner⟩ := tendsto_crossover_invariant_average A U hA hU hDiff hFix x
  refine ⟨y,hy,hLimit.congr' ?_,hInner⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact crossoverDiskTranslationAverage_apply_of_pos U hU hContinuous hR x

private theorem tendsto_crossover_diskRadiusShift (b : ℝ) :
    Tendsto (fun R : ℝ ↦ R+b) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop (M-b)] with R hR
  linarith

private theorem tendsto_crossover_diskRadiusShift_squareRatio (b : ℝ) :
    Tendsto (fun R : ℝ ↦ ((R+b)/R)^2) atTop (𝓝 1) := by
  have hInv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ : Tendsto (fun _ : ℝ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun R : ℝ ↦ (1+b*R⁻¹)^2) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero,one_pow] using
      (h₁.add (hInv.const_mul b)).pow 2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [add_div,div_self hR.ne',div_eq_mul_inv b]

theorem tendsto_crossover_shiftedDiskCount_of_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ→E) (Y : E) (hLimit : Tendsto (fun R : ℝ ↦ (Real.pi*R^2)⁻¹ • K R) atTop (𝓝 Y))
    (b : ℝ) :
    Tendsto (fun R : ℝ ↦ (Real.pi*R^2)⁻¹ • K (R+b)) atTop (𝓝 Y) := by
  have h := (tendsto_crossover_diskRadiusShift_squareRatio b).smul
    (hLimit.comp (tendsto_crossover_diskRadiusShift b))
  simp only [one_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-b)] with R hR hB
  simp only [Function.comp_apply,smul_smul]
  congr 1
  have hRb : 0<R+b := by linarith
  field_simp [Real.pi_pos.ne',hR.ne',hRb.ne']

end NHBandPoisson
