module

public import NHBandPoisson.RealDensityDerivativeChain
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! Total variation of two densities is the integrated absolute
difference and is preserved by measurable changes of coordinates. -/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem tvDist_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : X ≃ᵐ Y) :
    tvDist (P.map e) (Q.map e) = tvDist P Q := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition P Q
  let t := e.symm ⁻¹' s
  have ht : MeasurableSet t := e.symm.measurable hs.measurableSet
  have he : e ⁻¹' t = s := by ext x; simp [t]
  have he' : e ⁻¹' tᶜ = sᶜ := by rw [preimage_compl,he]
  have hH : IsHahnDecomposition (P.map e) (Q.map e) t := by
    refine ⟨ht,?_,?_⟩
    · rw [Measure.restrict_map e.measurable ht,Measure.restrict_map e.measurable ht,he]
      exact Measure.map_mono hs.le_on e.measurable
    · rw [Measure.restrict_map e.measurable ht.compl,Measure.restrict_map e.measurable ht.compl,he']
      exact Measure.map_mono hs.ge_on_compl e.measurable
  rw [hH.tvDist_eq,hs.tvDist_eq]
  simp only [measureReal_def,Measure.map_apply e.measurable ht,Measure.map_apply e.measurable ht.compl,he,he']

theorem integrable_of_measure_eq_withDensity_real {P : Measure ℝ} [IsFiniteMeasure P]
    {f : ℝ → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) : Integrable f := by
  have hMass : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ∞ := by
    have h := withDensity_apply (μ:=volume) (fun x ↦ ENNReal.ofReal (f x)) MeasurableSet.univ
    rw [← hP, Measure.restrict_univ] at h
    rw [← h]
    exact measure_ne_top _ _
  exact (integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable hMass).congr
    (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hfn x))

set_option maxHeartbeats 3400000 in
theorem tvDist_eq_integral_abs_sub_of_withDensity_real {P Q : Measure ℝ}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hDP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hDQ : Q = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    tvDist P Q = ∫ x, |f x-g x| := by
  let s := {x : ℝ | f x ≤ g x}
  have hs : MeasurableSet s := measurableSet_le hf hg
  have hS : IsHahnDecomposition P Q s := by
    refine ⟨hs,?_,?_⟩
    · rw [hDP,hDQ,restrict_withDensity hs,restrict_withDensity hs]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hs] with x hx
      exact ENNReal.ofReal_le_ofReal hx
    · rw [hDP,hDQ,restrict_withDensity hs.compl,restrict_withDensity hs.compl]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hs.compl] with x hx
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hx)
  have hP (t : Set ℝ) (ht : MeasurableSet t) : P.real t = ∫ x in t, f x := by
    rw [hDP,withDensity_real_apply_eq_integral
      hf.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top)
      ht.nullMeasurableSet]
    simp only [ENNReal.toReal_ofReal (hfn _)]
  have hQ (t : Set ℝ) (ht : MeasurableSet t) : Q.real t = ∫ x in t, g x := by
    rw [hDQ,withDensity_real_apply_eq_integral
      hg.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top)
      ht.nullMeasurableSet]
    simp only [ENNReal.toReal_ofReal (hgn _)]
  have hI := integrable_of_measure_eq_withDensity_real hf hfn hDP
  have hJ := integrable_of_measure_eq_withDensity_real hg hgn hDQ
  rw [hS.tvDist_eq,hP s hs,hQ s hs,hP sᶜ hs.compl,hQ sᶜ hs.compl,
    ← integral_sub hJ.integrableOn hI.integrableOn,← integral_sub hI.integrableOn hJ.integrableOn]
  have hA : (∫ x in s, g x-f x) = ∫ x in s, |f x-g x| := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx),neg_sub]
  have hB : (∫ x in sᶜ, f x-g x) = ∫ x in sᶜ, |f x-g x| := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    have h : ¬ f x ≤ g x := hx
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  have hfG : Integrable (fun x ↦ f x-g x) := hI.sub hJ
  rw [hA,hB]
  exact integral_add_compl hs hfG.abs

theorem tvDist_eq_integral_abs_sub_of_densityChains {P Q : Measure ℝ}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {m n : ℕ}
    (DP : RealDensityDerivativeChain P m) (DQ : RealDensityDerivativeChain Q n) :
    tvDist P Q = ∫ x, |DP.value 0 x-DQ.value 0 x| :=
  tvDist_eq_integral_abs_sub_of_withDensity_real
    (DP.bounds 0 (Nat.zero_le m)).continuous.measurable
    (DQ.bounds 0 (Nat.zero_le n)).continuous.measurable
    DP.nonneg DQ.nonneg DP.measure_eq_withDensity DQ.measure_eq_withDensity

end NHBandPoisson
