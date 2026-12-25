module

public import NHBandPoisson.CrossoverSmoothedLogarithmicPositive
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The positive smoothed kernel gives the disk-count discrepancy bound
for finite measures supported on the observation disk. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal

namespace NHBandPoisson

private theorem crossoverSmoothedLogarithmicDiskDensity_neg {r δ : ℝ} (hδ : 0<δ) (z : ℂ) :
    crossoverSmoothedLogarithmicDiskDensity r δ (-z)=crossoverSmoothedLogarithmicDiskDensity r δ z := by
  let μ := crossoverArcUniformDiskShift δ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hδ
  let K := crossoverLogarithmicDiskDensity r
  have hK : Measurable K := measurable_crossoverLogarithmicDiskDensity r
  have hNeg (u v : ℂ) : K (-z+ -u+ -v)=K (z+u+v) := by
    rw [← neg_add,← neg_add]
    simp only [K,crossoverLogarithmicDiskDensity,logarithmicDiskWeight,norm_neg]
  have hF : Measurable (fun w : ℂ × ℂ ↦ K (-z+w.1+w.2)) :=
    hK.comp ((measurable_const.add measurable_fst).add measurable_snd)
  unfold crossoverSmoothedLogarithmicDiskDensity
  rw [← (measurePreserving_neg_crossoverArcUniformDiskShift δ).lintegral_comp hF.lintegral_prod_right']
  apply lintegral_congr
  intro u
  change (∫⁻ v,K (-z+ -u+v) ∂μ)=_
  have hU : Measurable (fun v : ℂ ↦ K (-z+ -u+v)) := hK.comp (measurable_const.add measurable_id)
  rw [← (measurePreserving_neg_crossoverArcUniformDiskShift δ).lintegral_comp hU]
  exact lintegral_congr (fun v ↦ hNeg u v)

theorem integral_toReal_crossoverSmoothedLogarithmicDiskDensity {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) :
    Integrable (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal) ∧
      (∫ z,(crossoverSmoothedLogarithmicDiskDensity r δ z).toReal)=1 := by
  let K := crossoverSmoothedLogarithmicDiskDensity r δ
  have hK : Measurable K := measurable_crossoverSmoothedLogarithmicDiskDensity r δ hδ
  have hFin (z : ℂ) : K z<⊤ := (crossoverSmoothedLogarithmicDiskDensity_le hr hδ z).trans_lt ENNReal.ofReal_lt_top
  have hEq : (∫⁻ z,ENNReal.ofReal (K z).toReal)=1 := by
    simp only [ENNReal.ofReal_toReal ((hFin _).ne),K,lintegral_crossoverSmoothedLogarithmicDiskDensity hr hδ]
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hK.ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mp (hEq.trans_ne ENNReal.one_ne_top),?_⟩
  rw [integral_toReal hK.aemeasurable (ae_of_all _ hFin),show (∫⁻ z,K z)=1 from
    lintegral_crossoverSmoothedLogarithmicDiskDensity hr hδ,ENNReal.toReal_one]

private theorem integral_toReal_crossoverSmoothedLogarithmicDiskDensity_le {r δ : ℝ}
    (hr : 0<r) (hδ : 0<δ) (z : ℂ) :
    (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal≤(Real.pi*δ^2)⁻¹ := by
  have h := crossoverSmoothedLogarithmicDiskDensity_le hr hδ z
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at h'

private theorem crossoverDiskKernelEnergy_smoothed_symm
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    crossoverDiskKernelEnergy (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal) μ ν=
      crossoverDiskKernelEnergy (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal) ν μ := by
  let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
  have hM : Measurable K := (measurable_crossoverSmoothedLogarithmicDiskDensity r δ hδ).ennreal_toReal
  have hI : Integrable (fun p : ℂ × ℂ ↦ K (p.1-p.2)) (μ.prod ν) :=
    (integrable_const ((Real.pi*δ^2)⁻¹)).mono' (hM.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le
        (integral_toReal_crossoverSmoothedLogarithmicDiskDensity_le hr hδ _))
  change (∫ x,∫ y,K (x-y) ∂ν ∂μ)=∫ y,∫ x,K (y-x) ∂μ ∂ν
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  change (crossoverSmoothedLogarithmicDiskDensity r δ (x-y)).toReal=
    (crossoverSmoothedLogarithmicDiskDensity r δ (y-x)).toReal
  rw [← neg_sub, crossoverSmoothedLogarithmicDiskDensity_neg hδ]

private theorem crossoverDiskKernelEnergy_smoothed_quadratic_nonneg
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (ν : ι→Measure ℂ) [∀ i,IsFiniteMeasure (ν i)]
    {A : ℝ} (hA : 0≤A) (hSupp : ∀ i,∀ᵐ z ∂ν i,‖z‖≤A) (w : ι→ℝ) :
    0≤∑ i,∑ j,w i*w j*crossoverDiskKernelEnergy
      (fun z ↦ (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal) (ν i) (ν j) := by
  classical
  let X := ι × ℂ
  let tag (i : ι) (z : ℂ) : X := (i,z)
  have hTag (i : ι) : Measurable (tag i) := measurable_const.prodMk measurable_id
  let m (i : ι) := (ν i).map (tag i)
  have hM (i : ι) : IsFiniteMeasure (m i) := Measure.isFiniteMeasure_map (ν i) _
  let μ := Measure.sum m
  have : IsFiniteMeasure μ := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun i _ ↦ (hM i).measure_univ_lt_top)
  let x (p : X) := if ‖p.2‖≤A then p.2 else 0
  let v (p : X) := w p.1
  let B := ∑ i,‖w i‖
  have hx : Measurable x := measurable_snd.ite (measurableSet_le measurable_snd.norm measurable_const) measurable_const
  have hX (p : X) : ‖x p‖≤A := by
    change ‖if ‖p.2‖≤A then p.2 else 0‖≤A
    split
    · assumption
    · simpa using hA
  have hv : Measurable v := Measurable.of_discrete.comp measurable_fst
  have hB : 0≤B := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hV (p : X) : ‖v p‖≤B :=
    Finset.single_le_sum (f:=fun i ↦ ‖w i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p.1)
  let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
  let C := (Real.pi*δ^2)⁻¹
  have hK : Measurable K := (measurable_crossoverSmoothedLogarithmicDiskDensity r δ hδ).ennreal_toReal
  have hKC (z : ℂ) : ‖K z‖≤C := (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le
    (integral_toReal_crossoverSmoothedLogarithmicDiskDensity_le hr hδ z)
  let F (p : X × X) := (v p.1*v p.2)*K (x p.1-x p.2)
  have hF : Measurable F := ((hv.comp measurable_fst).mul (hv.comp measurable_snd)).mul
    (hK.comp ((hx.comp measurable_fst).sub (hx.comp measurable_snd)))
  have hI : Integrable F (μ.prod μ) := (integrable_const (B^2*C)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      simp only [F,norm_mul,pow_two]
      exact mul_le_mul (mul_le_mul (hV p.1) (hV p.2) (norm_nonneg _) hB) (hKC _) (norm_nonneg _) (mul_nonneg hB hB))
  have hPos : 0≤∫ p,F p ∂μ.prod μ := integral_crossoverSmoothedLogarithmicDiskDensity_quadratic_nonneg
    μ hr hδ x hx v hv hX hB hV
  have hProd : μ.prod μ=Measure.sum (fun p : ι × ι ↦ (m p.1).prod (m p.2)) :=
    Measure.prod_sum m m
  rw [hProd] at hI hPos
  rw [integral_sum_measure hI,tsum_fintype,Fintype.sum_prod_type] at hPos
  have hPair (i j : ι) : (∫ p,F p ∂(m i).prod (m j))=
      w i*w j*crossoverDiskKernelEnergy K (ν i) (ν j) := by
    rw [show (m i).prod (m j)=Measure.map (Prod.map (tag i) (tag j)) ((ν i).prod (ν j)) from
      Measure.map_prod_map _ _ (hTag i) (hTag j),integral_map
      ((hTag i).prodMap (hTag j)).aemeasurable hF.aestronglyMeasurable]
    have hV₀ : Integrable (fun p : ℂ × ℂ ↦ K (p.1-p.2)) ((ν i).prod (ν j)) :=
      (integrable_const C).mono' (hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ hKC _)
    rw [crossoverDiskKernelEnergy,← integral_prod _ hV₀,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν i) (ν:=ν j)).ae (hSupp i),
      (Measure.quasiMeasurePreserving_snd (μ:=ν i) (ν:=ν j)).ae (hSupp j)] with p hi hj
    change ‖p.1‖≤A at hi
    change ‖p.2‖≤A at hj
    change w i*w j*K ((if ‖p.1‖≤A then p.1 else 0)-(if ‖p.2‖≤A then p.2 else 0))=
      w i*w j*K (p.1-p.2)
    rw [if_pos hi,if_pos hj]
  simp only [hPair] at hPos
  exact hPos

/-- The smoothed logarithmic kernel controls the squared difference of
the masses of two finite measures on a compact disk. -/
theorem sq_mass_sub_le_crossoverSmoothedLogarithmicDiskEnergy
    {r δ c : ℝ} (hr : 0<r) (hδ : 0<δ) (x₀ : ℂ)
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ,x∈closedBall x₀ c) (hν : ∀ᵐ x ∂ν,x∈closedBall x₀ c) :
    let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
    (μ.real univ-ν.real univ)^2≤volume.real (closedBall x₀ (c+(r+2*δ)))*
      (crossoverDiskKernelEnergy K μ μ-2*crossoverDiskKernelEnergy K μ ν+crossoverDiskKernelEnergy K ν ν) := by
  intro K
  let R := r+2*δ
  have hR : 0≤R := by unfold R; positivity
  let ω := (volume : Measure ℂ).restrict (closedBall x₀ (c+R))
  have : IsFiniteMeasure ω := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let A := ‖x₀‖+|c|+R
  have hA : 0≤A := by unfold A; positivity
  have hRadius (z : ℂ) (hz : z∈closedBall x₀ (c+R)) : ‖z‖≤A := by
    have h₁ := norm_add_le (z-x₀) x₀
    have h₂ := mem_closedBall.mp hz
    rw [sub_add_cancel] at h₁
    rw [dist_eq_norm] at h₂
    unfold A
    linarith only [h₁,h₂,le_abs_self c]
  have hSub : closedBall x₀ c⊆closedBall x₀ (c+R) := closedBall_subset_closedBall (le_add_of_nonneg_right hR)
  let σ : Fin 3→Measure ℂ := ![μ,ν,ω]
  have hσ : ∀ i,IsFiniteMeasure (σ i) := by
    intro i
    fin_cases i
    · change IsFiniteMeasure μ
      infer_instance
    · change IsFiniteMeasure ν
      infer_instance
    · change IsFiniteMeasure ω
      infer_instance
  have hSupp : ∀ i,∀ᵐ z ∂σ i,‖z‖≤A := by
    intro i
    fin_cases i
    · exact hμ.mono (fun _ h ↦ hRadius _ (hSub h))
    · exact hν.mono (fun _ h ↦ hRadius _ (hSub h))
    · exact (ae_restrict_mem measurableSet_closedBall).mono hRadius
  have hK := integral_toReal_crossoverSmoothedLogarithmicDiskDensity hr hδ
  refine sq_mass_sub_le_crossoverDiskKernelEnergy hK.1 (fun _ ↦ ENNReal.toReal_nonneg) hK.2
    (fun z hz ↦ ?_) x₀ μ ν hμ hν ?_
  · rw [crossoverSmoothedLogarithmicDiskDensity_eq_zero_of_lt_norm r δ z hz,ENNReal.toReal_zero]
  let E := crossoverDiskKernelEnergy K
  change ∀ t : ℝ,0≤E ω ω*t^2-2*(E μ ω-E ν ω)*t+(E μ μ-2*E μ ν+E ν ν)
  intro t
  let w : Fin 3→ℝ := ![1,-1,-t]
  have h := crossoverDiskKernelEnergy_smoothed_quadratic_nonneg hr hδ σ hA hSupp w
  have hs₁ : E ν μ=E μ ν := crossoverDiskKernelEnergy_smoothed_symm hr hδ ν μ
  have hs₂ : E ω μ=E μ ω := crossoverDiskKernelEnergy_smoothed_symm hr hδ ω μ
  have hs₃ : E ω ν=E ν ω := crossoverDiskKernelEnergy_smoothed_symm hr hδ ω ν
  change 0≤∑ i,∑ j,w i*w j*E (σ i) (σ j) at h
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,σ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.isValue] at h
  rw [hs₁,hs₂,hs₃] at h
  convert h using 1
  ring

end NHBandPoisson
