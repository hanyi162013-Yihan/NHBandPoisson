module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! Clipping a sum with a nonnegative first summand at zero has
exponentially small Laplace cost when its Gaussian summand is concentrated. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem integral_exp_neg_add_sub_clipped_le_of_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {m V : ℝ} (hV : 0 < V) (hm : 1 ≤ m/V) :
    let ν := gaussianReal m V.toNNReal
    let W (p : Ω × ℝ) := X p.1+p.2
    0 ≤ (∫ p, Real.exp (-W p) ∂μ.prod ν) - (∫ p, Real.exp (-max (W p) 0) ∂μ.prod ν) ∧
      (∫ p, Real.exp (-W p) ∂μ.prod ν) - (∫ p, Real.exp (-max (W p) 0) ∂μ.prod ν) ≤
        Real.exp (-m^2/(2*V)) := by
  intro ν W
  let b := m/V
  let F (p : Ω × ℝ) := Real.exp (-W p)
  let G (p : Ω × ℝ) := Real.exp (-max (W p) 0)
  have hW : Measurable W := (hX.comp measurable_fst).add measurable_snd
  have hF : Measurable F := Real.continuous_exp.measurable.comp hW.neg
  have hG : Measurable G := Real.continuous_exp.measurable.comp (hW.max measurable_const).neg
  have hProxy (a : ℝ) : Integrable (fun p : Ω × ℝ ↦ Real.exp (a*p.2)) (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable
      (integrable_exp_mul_gaussianReal a)
  have hI : Integrable F (μ.prod ν) := by
    refine (hProxy (-1)).mono' hF.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F p from (Real.exp_pos _).le)]
    change Real.exp (-(X p.1+p.2)) ≤ Real.exp (-1*p.2)
    exact Real.exp_le_exp.mpr (by linarith [hX₀ p.1])
  have hJ : Integrable G (μ.prod ν) := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ G p from (Real.exp_pos _).le)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  have h0 (p : Ω × ℝ) : 0 ≤ F p-G p :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have hPoint (p : Ω × ℝ) : F p-G p ≤ Real.exp (-b*p.2) := by
    rcases le_or_gt 0 (W p) with hp | hp
    · change Real.exp (-W p) - Real.exp (-max (W p) 0) ≤ _
      rw [max_eq_left hp, sub_self]
      exact Real.exp_nonneg _
    · have hy : p.2 < 0 := by
        change X p.1+p.2 < 0 at hp
        linarith [hX₀ p.1]
      calc
        _ ≤ F p := sub_le_self _ (Real.exp_nonneg _)
        _ ≤ Real.exp (-p.2) := Real.exp_le_exp.mpr (by unfold W; linarith [hX₀ p.1])
        _ ≤ _ := Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonpos_right hm hy.le
          change b*p.2 ≤ 1*p.2 at h
          linarith)
  change 0 ≤ (∫ p, F p ∂μ.prod ν)-(∫ p, G p ∂μ.prod ν) ∧
    (∫ p, F p ∂μ.prod ν)-(∫ p, G p ∂μ.prod ν) ≤ _
  rw [← integral_sub hI hJ]
  refine ⟨integral_nonneg h0, (integral_mono (hI.sub hJ) (hProxy (-b)) hPoint).trans_eq ?_⟩
  rw [integral_fun_snd (μ := μ) (ν := ν) (fun x ↦ Real.exp (-b*x)),probReal_univ,one_smul]
  change mgf id (gaussianReal m V.toNNReal) (-b) = _
  rw [mgf_id_gaussianReal, Real.coe_toNNReal _ hV.le]
  congr 1
  unfold b
  field_simp [hV.ne'] <;> ring

end NHBandPoisson
