module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.ConditionalProbability

/-! Couplings of two conditioned fibers and of finite measures
with the same total mass. -/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The shared mass of a pair of fibers, distributed independently
according to their conditional laws. -/
def matchedFiberCoupling (μ : Measure Ω) (ν : Measure Ω') (U : Set Ω) (V : Set Ω') :
    Measure (Ω × Ω') :=
  min (μ U) (ν V) • (cond μ U).prod (cond ν V)

omit [IsFiniteMeasure μ] in
theorem map_fst_matchedFiberCoupling (U : Set Ω) (V : Set Ω') :
    (matchedFiberCoupling μ ν U V).map Prod.fst = min (μ U) (ν V) • cond μ U := by
  unfold matchedFiberCoupling
  by_cases h : ν V = 0
  · simp [h]
  let := cond_isProbabilityMeasure h
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,measure_univ,one_smul]

omit [IsFiniteMeasure ν] in
theorem map_snd_matchedFiberCoupling (U : Set Ω) (V : Set Ω') :
    (matchedFiberCoupling μ ν U V).map Prod.snd = min (μ U) (ν V) • cond ν V := by
  unfold matchedFiberCoupling
  by_cases h : μ U = 0
  · simp [h]
  let := cond_isProbabilityMeasure h
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,measure_univ,one_smul]

theorem matchedFiberCoupling_univ (U : Set Ω) (V : Set Ω') :
    matchedFiberCoupling μ ν U V univ = min (μ U) (ν V) := by
  rw [← preimage_univ (f:=Prod.fst),← Measure.map_apply measurable_fst MeasurableSet.univ,
    map_fst_matchedFiberCoupling]
  by_cases h : μ U = 0
  · simp [h]
  let := cond_isProbabilityMeasure h
  rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]

theorem smul_cond_le_restrict {U : Set Ω} {a : ℝ≥0∞} (ha : a ≤ μ U) :
    a • cond μ U ≤ μ.restrict U := by
  by_cases h : μ U = 0
  · rw [cond_eq_zero_of_meas_eq_zero h,smul_zero]
    exact bot_le
  have hscale : a * (μ U)⁻¹ ≤ 1 := calc
    _ ≤ μ U * (μ U)⁻¹ := by gcongr
    _ = 1 := ENNReal.mul_inv_cancel h (measure_ne_top μ U)
  rw [ProbabilityTheory.cond,smul_smul]
  apply Measure.le_iff.mpr
  intro s _
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ 1 * (μ.restrict U) s := by gcongr
    _ = _ := one_mul _

theorem matchedFiberCoupling_ae_mem {U : Set Ω} {V : Set Ω'} (hU : MeasurableSet U)
    (hV : MeasurableSet V) :
    ∀ᵐ p ∂matchedFiberCoupling μ ν U V, p.1 ∈ U ∧ p.2 ∈ V := by
  have h₁ : ∀ᵐ a ∂(matchedFiberCoupling μ ν U V).map Prod.fst, a ∈ U := by
    rw [map_fst_matchedFiberCoupling]
    exact ae_smul_measure (ae_cond_mem hU) _
  have h₂ : ∀ᵐ b ∂(matchedFiberCoupling μ ν U V).map Prod.snd, b ∈ V := by
    rw [map_snd_matchedFiberCoupling]
    exact ae_smul_measure (ae_cond_mem hV) _
  exact (ae_of_ae_map measurable_fst.aemeasurable h₁).and
    (ae_of_ae_map measurable_snd.aemeasurable h₂)

/-- Finite measures of equal mass admit a joint measure with precisely
those marginals, including when both measures are zero. -/
theorem exists_measureCoupling_of_equal_mass (h : μ univ = ν univ) :
    ∃ γ : Measure (Ω × Ω'), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν := by
  by_cases hz : μ univ = 0
  · have hμ : μ = 0 := measure_univ_eq_zero.mp hz
    have hν : ν = 0 := measure_univ_eq_zero.mp (h.symm.trans hz)
    exact ⟨0,by simp [hμ],by simp [hν]⟩
  refine ⟨(μ univ)⁻¹ • μ.prod ν,?_,?_⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,← h,smul_smul,
      ENNReal.inv_mul_cancel hz (measure_ne_top μ univ),one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,smul_smul,
      ENNReal.inv_mul_cancel hz (measure_ne_top μ univ),one_smul]

end NHBandPoisson
