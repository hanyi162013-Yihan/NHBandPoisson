module

public import NHBandPoisson.DensityNormalization
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Almost-everywhere convergence of probability densities implies
total variation convergence by integrating their pointwise minimum. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ≥0∞) (f : X → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hFM : ∀ n, (∫⁻ x, F n x ∂μ) = 1) (hfM : (∫⁻ x, f x ∂μ) = 1)
    (hPoint : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ tvDist (μ.withDensity (F n)) (μ.withDensity f)) atTop (𝓝 0) := by
  let P (n : ℕ) := μ.withDensity (F n)
  let Q := μ.withDensity f
  let h (n : ℕ) (x : X) := min (F n x) (f x)
  let A (n : ℕ) := μ.withDensity (h n)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
    change μ.withDensity (F n) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFM n]⟩
  let _ : IsProbabilityMeasure Q := ⟨by
    change μ.withDensity f univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hfM]⟩
  have hT : Tendsto (fun n ↦ ∫⁻ x, h n x ∂μ) atTop (𝓝 (1:ℝ≥0∞)) := by
    rw [← hfM]
    refine tendsto_lintegral_filter_of_dominated_convergence f
      (Eventually.of_forall fun n ↦ (hF n).min hf)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ min_le_right ..)
      (hfM.trans_ne ENNReal.one_ne_top) ?_
    filter_upwards [hPoint] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := f x))
  have hR : Tendsto (fun n ↦ (A n).real univ) atTop (𝓝 1) := by
    have hh := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hT
    rw [ENNReal.toReal_one] at hh
    refine hh.congr fun n ↦ ?_
    change (∫⁻ x, h n x ∂μ).toReal = (μ.withDensity (h n)).real univ
    rw [measureReal_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hBound := (hR.const_sub 1).const_mul (2:ℝ)
  simp only [sub_self,mul_zero] at hBound
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hBound
  have hP : A n ≤ P n := withDensity_mono (ae_of_all _ fun _ ↦ min_le_left ..)
  have hQ : A n ≤ Q := withDensity_mono (ae_of_all _ fun _ ↦ min_le_right ..)
  let _ : IsFiniteMeasure (A n) := isFiniteMeasure_of_le (P n) hP
  have hh := tvDist_triangle (P n) (A n) Q
  rw [tvDist_of_ge hP,tvDist_of_le hQ,
    show (P n).real univ = 1 from probReal_univ,show Q.real univ = 1 from probReal_univ] at hh
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 5100000 in
theorem tendsto_tvDist_normalizedDensityMeasure_of_ae_tendsto
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (D : Z × X → ℝ≥0∞) (hD : Measurable D) (a : X)
    (z : ℕ → Z) (z₀ : Z)
    (hP : ∀ n : ℕ, densityPartition μ D (z n) ≠ 0 ∧ densityPartition μ D (z n) ≠ ∞)
    (hP₀ : densityPartition μ D z₀ ≠ 0 ∧ densityPartition μ D z₀ ≠ ∞)
    (hMass : Tendsto (fun n ↦ densityPartition μ D (z n)) atTop (𝓝 (densityPartition μ D z₀)))
    (hPoint : ∀ᵐ x ∂μ, Tendsto (fun n ↦ D (z n,x)) atTop (𝓝 (D (z₀,x)))) :
    Tendsto (fun n ↦ tvDist (normalizedDensityMeasure μ D a (z n)) (normalizedDensityMeasure μ D a z₀))
      atTop (𝓝 0) := by
  let G (w : Z) (x : X) := (densityPartition μ D w)⁻¹*D (w,x)
  have hG (w : Z) : Measurable (G w) := (hD.comp (measurable_const.prodMk measurable_id)).const_mul _
  have hM (w : Z) (h₀ : densityPartition μ D w ≠ 0) (hTop : densityPartition μ D w ≠ ∞) :
      (∫⁻ x, G w x ∂μ) = 1 := by
    let Di (x : X) := D (w,x)
    have hDi : Measurable Di := hD.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ x, (densityPartition μ D w)⁻¹*Di x ∂μ) = 1
    rw [lintegral_const_mul _ hDi]
    exact ENNReal.inv_mul_cancel h₀ hTop
  have hEq (w : Z) (h₀ : densityPartition μ D w ≠ 0) :
      μ.withDensity (G w) = normalizedDensityMeasure μ D a w := by
    rw [normalizedDensityMeasure, ite_eq_right h₀]
    exact withDensity_smul _ (hD.comp (measurable_const.prodMk measurable_id))
  have hNum : ∀ᵐ x ∂μ, D (z₀,x) ≠ ∞ :=
    (ae_lt_top (hD.comp (measurable_const.prodMk measurable_id)) hP₀.2).mono fun _ h ↦ h.ne
  have hAll : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G (z n) x) atTop (𝓝 (G z₀ x)) := by
    filter_upwards [hPoint,hNum] with x hx hf
    exact ENNReal.Tendsto.mul hMass.inv (Or.inr hf) hx (Or.inr (ENNReal.inv_ne_top.mpr hP₀.1))
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one μ (fun n ↦ G (z n)) (G z₀)
    (fun n ↦ hG (z n)) (hG z₀) (fun n ↦ hM (z n) (hP n).1 (hP n).2)
    (hM z₀ hP₀.1 hP₀.2) hAll
  exact h.congr fun n ↦ by rw [hEq (z n) (hP n).1,hEq z₀ hP₀.1]

end NHBandPoisson
