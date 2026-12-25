module

public import NHBandPoisson.RealProbabilityQuantile
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Measure.Prod

/-! The quantiles of a family with measurable CDF evaluations
are jointly measurable. Positive gamma shape and rate families
satisfy the required CDF condition. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_parametric_realProbabilityQuantile {Λ : Type*} [MeasurableSpace Λ]
    (P : Λ → Measure ℝ) (hP : ∀ t : ℝ, Measurable (fun a ↦ cdf (P a) t)) :
    Measurable (fun p : Λ × ℝ ↦ realProbabilityQuantile (P p.1) p.2) := by
  refine measurable_of_Iic fun t ↦ ?_
  let A : Set (Λ × ℝ) := Prod.snd ⁻¹' Ioo (0:ℝ) 1
  let S : Set (Λ × ℝ) := {p | p.2 ≤ cdf (P p.1) t}
  have hA : MeasurableSet A := measurableSet_Ioo.preimage measurable_snd
  have hS : MeasurableSet S := measurableSet_le measurable_snd ((hP t).comp measurable_fst)
  have he : (fun p : Λ × ℝ ↦ realProbabilityQuantile (P p.1) p.2) ⁻¹' Iic t =
      (A ∩ S) ∪ (Aᶜ ∩ if 0 ≤ t then univ else ∅) := by
    ext p
    change realProbabilityQuantile (P p.1) p.2 ≤ t ↔
      (p.2 ∈ Ioo (0:ℝ) 1 ∧ p.2 ≤ cdf (P p.1) t) ∨
        (p.2 ∉ Ioo (0:ℝ) 1 ∧ p ∈ (if 0 ≤ t then univ else ∅))
    by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
    · simp [hp,realProbabilityQuantile_le_iff (P p.1) hp]
    · by_cases ht : 0 ≤ t <;> simp [realProbabilityQuantile,hp,ht]
  rw [he]
  refine (hA.inter hS).union (hA.compl.inter ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

theorem measurable_gammaMeasure_cdf {Λ : Type*} [MeasurableSpace Λ]
    {a r : Λ → ℝ} (ha : Measurable a) (hr : Measurable r)
    (ha₀ : ∀ l, 0 < a l) (hr₀ : ∀ l, 0 < r l) (t : ℝ) :
    Measurable (fun l ↦ cdf (gammaMeasure (a l) (r l)) t) := by
  let G (l : Λ) (x : ℝ) : ℝ≥0∞ :=
    if 0 < x then ENNReal.ofReal (Real.exp (Real.log (r l)*a l)/Real.Gamma (a l)*
      Real.exp (Real.log x*(a l-1))*Real.exp (-(r l*x))) else 0
  have hΓ : Measurable (fun l ↦ Real.Gamma (a l)) := by
    let a' (l : Λ) : Ioi (0:ℝ) := ⟨a l,ha₀ l⟩
    have ha' : Measurable a' := ha.subtype_mk (h:=fun l ↦ ha₀ l)
    exact (continuousOn_iff_continuous_domRestrict.mp Real.differentiableOn_Gamma_Ioi.continuousOn).measurable.comp ha'
  have hG : Measurable (fun p : Λ × ℝ ↦ G p.1 p.2) := by
    have hA : Measurable (fun p : Λ × ℝ ↦ a p.1) := ha.comp measurable_fst
    have hR : Measurable (fun p : Λ × ℝ ↦ r p.1) := hr.comp measurable_fst
    have hLogR := Real.measurable_log.comp hR
    have hLogX := Real.measurable_log.comp (measurable_snd : Measurable (Prod.snd : Λ × ℝ → ℝ))
    have hE₁ := Real.continuous_exp.measurable.comp (hLogR.mul hA)
    have hE₂ := Real.continuous_exp.measurable.comp (hLogX.mul (hA.sub_const 1))
    have hE₃ := Real.continuous_exp.measurable.comp ((hR.mul measurable_snd).neg)
    exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
      (((hE₁.div (hΓ.comp measurable_fst)).mul hE₂).mul hE₃).ennreal_ofReal measurable_const
  have hP : Measurable (fun l ↦ ∫⁻ x in Iic t, G l x) :=
    hG.lintegral_prod_right (ν:=volume.restrict (Iic t))
  have hEq (l : Λ) : cdf (gammaMeasure (a l) (r l)) t = (∫⁻ x in Iic t, G l x).toReal := by
    haveI : IsProbabilityMeasure (gammaMeasure (a l) (r l)) := isProbabilityMeasure_gammaMeasure (ha₀ l) (hr₀ l)
    rw [cdf_eq_real,measureReal_def,gammaMeasure,withDensity_apply _ measurableSet_Iic]
    congr 1
    apply lintegral_congr_ae
    have hNe : ∀ᵐ x ∂volume.restrict (Iic t), x ≠ (0:ℝ) := by
      apply ae_iff.mpr
      simp only [not_not]
      exact measure_singleton 0
    filter_upwards [hNe] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [G,gammaPDF,gammaPDFReal,h.not_ge,h.not_gt]
    · simp only [G,gammaPDF,gammaPDFReal,ite_eq_left h,ite_eq_left h.le,
        Real.rpow_def_of_pos h,Real.rpow_def_of_pos (hr₀ l)]
  rw [show (fun l ↦ cdf (gammaMeasure (a l) (r l)) t) = _ from funext hEq]
  exact hP.ennreal_toReal

set_option maxHeartbeats 1600000 in
theorem measurable_parametric_gammaQuantile {Λ : Type*} [MeasurableSpace Λ]
    {a r : Λ → ℝ} (ha : Measurable a) (hr : Measurable r)
    (ha₀ : ∀ l, 0 < a l) (hr₀ : ∀ l, 0 < r l) :
    Measurable (fun p : Λ × ℝ ↦ realProbabilityQuantile (gammaMeasure (a p.1) (r p.1)) p.2) :=
  measurable_parametric_realProbabilityQuantile (fun l ↦ gammaMeasure (a l) (r l))
    (measurable_gammaMeasure_cdf ha hr ha₀ hr₀)

end NHBandPoisson
