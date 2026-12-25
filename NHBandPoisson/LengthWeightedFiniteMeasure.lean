module

public import NHBandPoisson.MeasurableSegmentSwitchMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Length weighting preserves weak convergence when the limiting
first moment is finite and bounds the first moments in the sequence. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

def weightedFiniteMeasure {X : Type*} [MeasurableSpace X] (w : X → ℝ≥0∞)
    (M : FiniteMeasure X) : FiniteMeasure X :=
  finiteOrZeroMeasure (M.toMeasure.withDensity w)

theorem measurable_weightedFiniteMeasure {X : Type*} [MeasurableSpace X]
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (weightedFiniteMeasure w) := by
  have hW : Measurable (fun N : Measure X ↦ N.withDensity w) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp_rw [withDensity_apply _ hB,← lintegral_indicator hB]
    exact Measure.measurable_lintegral (hw.indicator hB)
  exact measurable_finiteOrZeroMeasure.comp (hW.comp measurable_subtype_coe)

theorem weightedFiniteMeasure_toMeasure {X : Type*} [MeasurableSpace X]
    {w : X → ℝ≥0∞} {M : FiniteMeasure X} (hM : (∫⁻ x,w x ∂M.toMeasure) < ∞) :
    (weightedFiniteMeasure w M).toMeasure = M.toMeasure.withDensity w := by
  have : IsFiniteMeasure (M.toMeasure.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hM⟩
  exact finiteOrZeroMeasure_coe _

theorem weightedFiniteMeasure_real_univ {X : Type*} [MeasurableSpace X]
    {w : X → ℝ≥0∞} {M : FiniteMeasure X} (hM : (∫⁻ x,w x ∂M.toMeasure) < ∞) :
    (weightedFiniteMeasure w M).toMeasure.real univ = (∫⁻ x,w x ∂M.toMeasure).toReal := by
  rw [weightedFiniteMeasure_toMeasure hM,measureReal_def,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

def lengthWeightCap (k : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ := min x k

theorem continuous_lengthWeightCap (k : ℕ) : Continuous (lengthWeightCap k) :=
  continuous_id.min continuous_const

theorem continuous_lengthWeightCap_toReal (k : ℕ) :
    Continuous (fun x ↦ (lengthWeightCap k x).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hFin : lengthWeightCap k x ≠ ∞ := (min_le_right x (k:ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top k) |>.ne
  exact (ENNReal.continuousAt_toReal hFin).comp (f := lengthWeightCap k) (continuous_lengthWeightCap k).continuousAt

theorem lintegral_lengthWeightCap_lt_top (k : ℕ) (M : FiniteMeasure ℝ≥0∞) :
    (∫⁻ x, lengthWeightCap k x ∂M.toMeasure) < ∞ := by
  calc
    _ ≤ ∫⁻ _ : ℝ≥0∞, (k:ℝ≥0∞) ∂M.toMeasure := lintegral_mono fun x ↦ min_le_right x _
    _ < ∞ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) (measure_lt_top _ _)

theorem tendsto_lintegral_lengthWeightCap (M : FiniteMeasure ℝ≥0∞) :
    Tendsto (fun k : ℕ ↦ ∫⁻ x, lengthWeightCap k x ∂M.toMeasure) atTop
      (𝓝 (∫⁻ x,x ∂M.toMeasure)) := by
  have hMono : Monotone (fun k : ℕ ↦ lengthWeightCap k) :=
    fun _ _ h x ↦ min_le_min_left x (by exact_mod_cast h)
  have hEq : (fun x : ℝ≥0∞ ↦ ⨆ k, lengthWeightCap k x) = id := by
    funext x
    change (⨆ k : ℕ, x ⊓ (k:ℝ≥0∞)) = x
    rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  have h := tendsto_atTop_iSup (f := fun k ↦ ∫⁻ x, lengthWeightCap k x ∂M.toMeasure)
    (fun _ _ h ↦ lintegral_mono (hMono h))
  rw [← lintegral_iSup (fun k ↦ (continuous_lengthWeightCap k).measurable) hMono,hEq] at h
  exact h

theorem tendsto_weightedFiniteMeasure_lengthWeightCap {ι : Type*} {l : Filter ι}
    {X : ι → FiniteMeasure ℝ≥0∞} {M : FiniteMeasure ℝ≥0∞}
    (hX : Tendsto X l (𝓝 M)) (k : ℕ) :
    Tendsto (fun n ↦ weightedFiniteMeasure (lengthWeightCap k) (X n)) l
      (𝓝 (weightedFiniteMeasure (lengthWeightCap k) M)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  let A := BoundedContinuousFunction.mkOfCompact
    (⟨fun x : ℝ≥0∞ ↦ (lengthWeightCap k x).toReal*f x,
      (continuous_lengthWeightCap_toReal k).mul f.continuous⟩ : C(ℝ≥0∞,ℝ))
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hX A
  have hI (N : FiniteMeasure ℝ≥0∞) :
      (∫ x,f x ∂(weightedFiniteMeasure (lengthWeightCap k) N).toMeasure) = ∫ x,A x ∂N.toMeasure := by
    rw [weightedFiniteMeasure_toMeasure (lintegral_lengthWeightCap_lt_top k N),
      integral_withDensity_eq_integral_toReal_smul (continuous_lengthWeightCap k).measurable
        (ae_of_all _ fun x ↦ (min_le_right x (k:ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top k))]
    rfl
  simpa only [hI] using h

private theorem abs_integral_sub_le_of_measure_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) (f : BoundedContinuousFunction X ℝ) :
    |(∫ x,f x ∂μ)-(∫ x,f x ∂ν)| ≤ ‖f‖*(μ.real univ-ν.real univ) := by
  let E := μ - ν
  have hE : E + ν = μ := Measure.sub_add_cancel_of_le h
  have : IsFiniteMeasure E := isFiniteMeasure_of_le _ (Measure.sub_le (μ := μ) (ν := ν))
  have hI : (∫ x,f x ∂μ) = (∫ x,f x ∂E)+(∫ x,f x ∂ν) := by
    rw [← hE,integral_add_measure (f.integrable E) (f.integrable ν)]
  have hR : μ.real univ = E.real univ+ν.real univ := by
    rw [← hE,measureReal_add_apply]
  rw [hI,add_sub_cancel_right,hR,add_sub_cancel_right,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)

set_option maxHeartbeats 12000000 in
theorem tendsto_lengthWeightedFiniteMeasure {ι : Type*} {l : Filter ι}
    {X : ι → FiniteMeasure ℝ≥0∞} {M : FiniteMeasure ℝ≥0∞}
    (hX : Tendsto X l (𝓝 M)) (hM : (∫⁻ x,x ∂M.toMeasure) < ∞)
    (hBound : ∀ n, (∫⁻ x,x ∂(X n).toMeasure) ≤ ∫⁻ x,x ∂M.toMeasure) :
    Tendsto (fun n ↦ weightedFiniteMeasure id (X n)) l (𝓝 (weightedFiniteMeasure id M)) := by
  let V (N : FiniteMeasure ℝ≥0∞) := weightedFiniteMeasure id N
  let C (k : ℕ) (N : FiniteMeasure ℝ≥0∞) := weightedFiniteMeasure (lengthWeightCap k) N
  have hFin (n : ι) : (∫⁻ x,x ∂(X n).toMeasure) < ∞ := (hBound n).trans_lt hM
  have hUpper (n : ι) : (V (X n)).toMeasure.real univ ≤ (V M).toMeasure.real univ := by
    change (weightedFiniteMeasure id (X n)).toMeasure.real univ ≤
      (weightedFiniteMeasure id M).toMeasure.real univ
    rw [weightedFiniteMeasure_real_univ (w := id) (hFin n),weightedFiniteMeasure_real_univ (w := id) hM]
    exact ENNReal.toReal_mono hM.ne (hBound n)
  have hLe (N : FiniteMeasure ℝ≥0∞) (hN : (∫⁻ x,x ∂N.toMeasure) < ∞) (k : ℕ) :
      (C k N).toMeasure ≤ (V N).toMeasure := by
    change (weightedFiniteMeasure (lengthWeightCap k) N).toMeasure ≤ (weightedFiniteMeasure id N).toMeasure
    rw [weightedFiniteMeasure_toMeasure (lintegral_lengthWeightCap_lt_top k N),
      weightedFiniteMeasure_toMeasure (w := id) hN]
    exact withDensity_mono (ae_of_all _ fun x ↦ min_le_left x (k:ℝ≥0∞))
  have hMassCap : Tendsto (fun k : ℕ ↦ (C k M).toMeasure.real univ) atTop (𝓝 ((V M).toMeasure.real univ)) := by
    change Tendsto (fun k : ℕ ↦ (weightedFiniteMeasure (lengthWeightCap k) M).toMeasure.real univ)
      atTop (𝓝 ((weightedFiniteMeasure id M).toMeasure.real univ))
    simp_rw [weightedFiniteMeasure_real_univ (lintegral_lengthWeightCap_lt_top _ M),
      weightedFiniteMeasure_real_univ (w := id) hM]
    exact (ENNReal.continuousAt_toReal hM.ne).tendsto.comp (tendsto_lintegral_lengthWeightCap M)
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(4*(‖f‖+1))
  have hd : 0 < d := div_pos hε (by positivity)
  have hdBound : ‖f‖*d ≤ ε/4 := by
    have h : (‖f‖+1)*d = ε/4 := by dsimp [d]; field_simp
    nlinarith
  have hLarge : ∀ᶠ k : ℕ in atTop, (V M).toMeasure.real univ-d/2 < (C k M).toMeasure.real univ :=
    hMassCap (Ioi_mem_nhds (sub_lt_self _ (half_pos hd)))
  obtain ⟨k,hk⟩ := hLarge.exists
  have hCap := tendsto_weightedFiniteMeasure_lengthWeightCap hX k
  have hCapMass : Tendsto (fun n ↦ (C k (X n)).toMeasure.real univ) l
      (𝓝 ((C k M).toMeasure.real univ)) := by
    have h := (FiniteMeasure.continuous_mass.tendsto (C k M)).comp hCap
    exact NNReal.tendsto_coe.mpr h
  have hTest := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hCap f
  filter_upwards [hCapMass (Ioi_mem_nhds (by linarith : (V M).toMeasure.real univ-d < (C k M).toMeasure.real univ)),
    Metric.tendsto_nhds.mp hTest (ε/4) (by positivity)] with n hn hf
  change (V M).toMeasure.real univ-d < (C k (X n)).toMeasure.real univ at hn
  rw [Real.dist_eq] at hf ⊢
  have hErrN := abs_integral_sub_le_of_measure_le (hLe (X n) (hFin n) k) f
  have hErrM := abs_integral_sub_le_of_measure_le (hLe M hM k) f
  have h₁ : |(∫ x,f x ∂(V (X n)).toMeasure)-(∫ x,f x ∂(C k (X n)).toMeasure)| ≤ ε/4 :=
    hErrN.trans ((mul_le_mul_of_nonneg_left (by linarith [hUpper n] : _ ≤ d) (norm_nonneg f)).trans hdBound)
  have h₂ : |(∫ x,f x ∂(C k M).toMeasure)-(∫ x,f x ∂(V M).toMeasure)| ≤ ε/4 := by
    rw [abs_sub_comm]
    exact hErrM.trans ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ d) (norm_nonneg f)).trans hdBound)
  let J₀ := ∫ x,f x ∂(V (X n)).toMeasure
  let J₁ := ∫ x,f x ∂(C k (X n)).toMeasure
  let J₂ := ∫ x,f x ∂(C k M).toMeasure
  let J₃ := ∫ x,f x ∂(V M).toMeasure
  change |J₀-J₃| < ε
  change |J₁-J₂| < ε/4 at hf
  change |J₀-J₁| ≤ ε/4 at h₁
  change |J₂-J₃| ≤ ε/4 at h₂
  have hTri₁ := abs_sub_le J₀ J₁ J₃
  have hTri₂ := abs_sub_le J₁ J₂ J₃
  linarith


end NHBandPoisson
