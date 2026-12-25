module

public import NHBandPoisson.LocalizedProbabilityTotalVariation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! A joint law whose density depends little on the first coordinate in
a high-probability rectangle is close to a product law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem exists_tvDist_prod_le_of_rectangular_density_ratio {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure X) [IsProbabilityMeasure γ] (ν : Measure Y) [SigmaFinite ν]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hγ : 0 < γ.real A) (hP : P (A ×ˢ B) ≠ 0)
    {d : ℝ} (hd : 1 ≤ d)
    {f : X × Y → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hDensity : P = (γ.prod ν).withDensity f)
    (hLower : ∀ z ∈ A ×ˢ B, g z.2 ≤ ENNReal.ofReal d*f z)
    (hUpper : ∀ z ∈ A ×ˢ B, f z ≤ ENNReal.ofReal d*g z.2) :
    ∃ Q : ProbabilityMeasure Y,
      tvDist P (γ.prod (Q : Measure Y)) ≤
        2*(d^2/γ.real A-1)+2*(P.real (A ×ˢ B)ᶜ+γ.real Aᶜ) := by
  let S := A ×ˢ B
  let c := ENNReal.ofReal d
  let μ := γ.prod ν
  let β := (ν.restrict B).withDensity g
  let R := (γ.restrict A).prod β
  have hS : MeasurableSet S := hA.prod hB
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hG : Measurable (fun z : X × Y ↦ g z.2) := hg.comp measurable_snd
  have hR : R = μ.withDensity (S.indicator (fun z ↦ g z.2)) := by
    unfold R β μ
    rw [prod_withDensity_right hg,Measure.prod_restrict,withDensity_indicator hS]
  have hPr : P.restrict S = μ.withDensity (S.indicator f) := by
    rw [hDensity,withDensity_indicator hS,restrict_withDensity hS]
  have hRle : R ≤ c • P.restrict S := by
    rw [hR,hPr,← withDensity_smul c (hf.indicator hS)]
    apply withDensity_mono
    exact ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ S
      · simpa only [indicator_of_mem hz,Pi.smul_apply,smul_eq_mul] using hLower z hz
      · simp only [indicator_of_notMem hz,Pi.smul_apply,smul_eq_mul,mul_zero,le_rfl]
  have hPle : P.restrict S ≤ c • R := by
    rw [hR,hPr,← withDensity_smul c (hG.indicator hS)]
    apply withDensity_mono
    exact ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ S
      · simpa only [indicator_of_mem hz,Pi.smul_apply,smul_eq_mul] using hUpper z hz
      · simp only [indicator_of_notMem hz,Pi.smul_apply,smul_eq_mul,mul_zero,le_rfl]
  have hRmass : R univ = γ A*β univ := by
    unfold R
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ]
  have hRbound : γ A*β univ ≤ c := by
    rw [← hRmass]
    have h := hRle univ
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_of_le_one_right (by simp) (prob_le_one (μ := P)))
  have hβ₀ : β univ ≠ 0 := by
    intro he
    have h := hPle univ
    rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,hRmass,he,mul_zero,mul_zero] at h
    exact hP (le_antisymm h bot_le)
  have hγ₀ : γ A ≠ 0 := by
    intro hz
    have : γ.real A = 0 := by simp [measureReal_def,hz]
    exact hγ.ne' this
  have hβFin : β univ ≠ ∞ := by
    intro he
    rw [he,ENNReal.mul_top hγ₀] at hRbound
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hRbound)
  let _ : IsFiniteMeasure β := ⟨hβFin.lt_top⟩
  let η : Measure Y := (β univ)⁻¹ • β
  let _ : IsProbabilityMeasure η := ⟨by
    unfold η
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hβ₀ hβFin]⟩
  refine ⟨⟨η,inferInstance⟩,?_⟩
  let Q := γ.prod η
  have hβB : β.restrict B = β := by
    unfold β
    rw [restrict_withDensity hB,Measure.restrict_restrict hB,inter_self]
  have hηB : η.restrict B = η := by
    rw [show η = (β univ)⁻¹ • β from rfl,Measure.restrict_smul,hβB]
  have hQ : β univ • Q.restrict S = R := by
    unfold Q S
    rw [← Measure.prod_restrict,hηB]
    change β univ • ((γ.restrict A).prod ((β univ)⁻¹ • β)) = _
    rw [Measure.prod_smul_right,smul_smul,ENNReal.mul_inv_cancel hβ₀ hβFin,one_smul]
  have hQ_S : Q.real S = γ.real A := by
    rw [measureReal_def,show Q S = γ A*η B from Measure.prod_prod _ _]
    have hFull : η B = 1 := by
      rw [← Measure.restrict_apply_univ,hηB,measure_univ]
    rw [hFull,mul_one,measureReal_def]
  have hQ_out : Q.real Sᶜ = γ.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hS,probReal_compl_eq_one_sub hA,hQ_S]
  have hβBound : β.real univ ≤ d/γ.real A := by
    apply (le_div_iff₀ hγ).mpr
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRbound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd₀] at h
    simpa only [measureReal_def,mul_comm] using h
  have hCoeff : c*β univ ≤ ENNReal.ofReal (d^2/γ.real A) := by
    have h := mul_le_mul_of_nonneg_left hβBound hd₀
    have hEq : d*(d/γ.real A) = d^2/γ.real A := by ring
    rw [hEq] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul hd₀,measureReal_def,ENNReal.ofReal_toReal hβFin] at he
    exact he
  have hC : 1 ≤ d^2/γ.real A := by
    have hle : γ.real A ≤ 1 := by
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact (le_div_iff₀ hγ).mpr (by nlinarith only [hle,hd,sq_nonneg (d-1)])
  have hComp : P.restrict S ≤ ENNReal.ofReal (d^2/γ.real A) • Q.restrict S := by
    apply hPle.trans
    rw [← hQ,smul_smul]
    intro T
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul' hCoeff le_rfl
  have h := tvDist_le_of_restrict_le_smul P Q hS hC hComp
  rwa [hQ_out] at h

end NHBandPoisson
