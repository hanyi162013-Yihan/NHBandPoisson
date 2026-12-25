module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability

/-! Conditioning a random measure on total mass one selects a
probability component of its normalized mean measure. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem bind_restrict_le_bind {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (D : Set Ω) {K : Ω → Measure Y} (hK : Measurable K) :
    (μ.restrict D).bind K ≤ μ.bind K := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB hK.aemeasurable,Measure.bind_apply hB hK.aemeasurable]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem bind_restrict_univ_of_mass_one {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) {D : Set Ω} (hD : MeasurableSet D) {K : Ω → Measure Y} (hK : Measurable K)
    (hOne : ∀ p ∈ D, K p univ = 1) :
    (μ.restrict D).bind K univ = μ D := by
  rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable,
    lintegral_congr_ae ((ae_restrict_mem hD).mono fun p hp ↦ hOne p hp),
    lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem bind_cond_isProbabilityMeasure_of_mass_one {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : Set Ω} (hD : MeasurableSet D) (hPos : μ D ≠ 0)
    {K : Ω → Measure Y} (hK : Measurable K) (hOne : ∀ p ∈ D, K p univ = 1) :
    IsProbabilityMeasure ((cond μ D).bind K) := by
  constructor
  rw [ProbabilityTheory.cond,Measure.bind_smul _ _ hK.aemeasurable,
    Measure.smul_apply,smul_eq_mul,bind_restrict_univ_of_mass_one μ hD hK hOne,
    ENNReal.inv_mul_cancel hPos (measure_ne_top μ D)]

theorem abs_real_cond_bind_sub_le_of_mass_one {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D : Set Ω} (hD : MeasurableSet D) (hPos : μ D ≠ 0)
    {K : Ω → Measure Y} (hK : Measurable K) (hOne : ∀ p ∈ D, K p univ = 1)
    {m : ℝ} (hm : 0 < m) {Q : Measure Y} [IsProbabilityMeasure Q]
    (hMean : μ.bind K = ENNReal.ofReal m • Q)
    {B : Set Y} (hB : MeasurableSet B) :
    |((cond μ D).bind K).real B-Q.real B| ≤ 1-μ.real D/m := by
  let P := (cond μ D).bind K
  have : IsProbabilityMeasure P := bind_cond_isProbabilityMeasure_of_mass_one μ hD hPos hK hOne
  have hSplit : (μ.restrict D).bind K = μ D • P := by
    change _ = μ D • ((cond μ D).bind K)
    rw [ProbabilityTheory.cond,Measure.bind_smul _ _ hK.aemeasurable,smul_smul,
      ENNReal.mul_inv_cancel hPos (measure_ne_top μ D),one_smul]
  have hLe := bind_restrict_le_bind μ D hK
  rw [hSplit,hMean] at hLe
  have hEval (T : Set Y) : μ.real D/m * P.real T ≤ Q.real T := by
    have h := hLe T
    rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul] at h
    have hR := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q T)) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le] at hR
    change μ.real D * P.real T ≤ m*Q.real T at hR
    rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_comm (Q.real T)]
    exact hR
  have hA : μ.real D/m ≤ 1 := by simpa only [probReal_univ,mul_one] using hEval univ
  have hL := hEval B
  have hU := hEval Bᶜ
  rw [measureReal_compl hB,measureReal_compl hB,probReal_univ,probReal_univ] at hU
  change |P.real B-Q.real B| ≤ 1-μ.real D/m
  have h0 : 0 ≤ (1-μ.real D/m) * P.real B := mul_nonneg (sub_nonneg.mpr hA) measureReal_nonneg
  have h1 : (1-μ.real D/m) * P.real B ≤ 1-μ.real D/m :=
    mul_le_of_le_one_right (sub_nonneg.mpr hA) measureReal_le_one
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end NHBandPoisson
