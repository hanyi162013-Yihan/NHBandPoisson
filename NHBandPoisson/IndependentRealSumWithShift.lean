module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Independent sums with a deterministic shift preserve nonnegativity,
add their means, and multiply their Laplace transforms. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

def independentRealSumWithShiftLaw (d : ℝ) (P Q : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (P.prod Q).map (fun p ↦ d+p.1+p.2)

theorem map_prod_add_withShift_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite ν] {X : Ω → ℝ} {Y : Ξ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (d : ℝ) :
    (μ.prod ν).map (fun p ↦ d+X p.1+Y p.2) =
      ((μ.map X).prod (ν.map Y)).map (fun p ↦ d+p.1+p.2) := by
  rw [Measure.map_prod_map μ ν hX hY,Measure.map_map]
  · rfl
  · exact (measurable_fst.const_add _).add measurable_snd
  · exact (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)

theorem ae_independentRealSumWithShiftLaw_nonneg {d : ℝ} (hd : 0 ≤ d)
    {P Q : ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x)
    (hQ : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x) :
    ∀ᵐ t ∂(independentRealSumWithShiftLaw d P Q : Measure ℝ), 0 ≤ t := by
  let F (p : ℝ × ℝ) := d+p.1+p.2
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  change ∀ᵐ t ∂((P : Measure ℝ).prod (Q : Measure ℝ)).map F, 0 ≤ t
  refine (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,Measure.quasiMeasurePreserving_snd.ae hQ]
    with p hp hq
  exact add_nonneg (add_nonneg hd hp) hq

theorem integrable_id_and_mean_independentRealSumWithShiftLaw (d : ℝ)
    {P Q : ProbabilityMeasure ℝ} (hP : Integrable id (P : Measure ℝ)) (hQ : Integrable id (Q : Measure ℝ)) :
    let R := (independentRealSumWithShiftLaw d P Q : Measure ℝ)
    Integrable id R ∧ (∫ t, t ∂R) = d+(∫ x, x ∂(P : Measure ℝ))+(∫ x, x ∂(Q : Measure ℝ)) := by
  intro R
  let μ := (P : Measure ℝ).prod (Q : Measure ℝ)
  let F (p : ℝ × ℝ) := d+p.1+p.2
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  have h₁ : μ.map Prod.fst = (P : Measure ℝ) := by
    unfold μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h₂ : μ.map Prod.snd = (Q : Measure ℝ) := by
    unfold μ
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hPI : Integrable (fun p : ℝ × ℝ ↦ p.1) μ :=
    (show MeasurePreserving Prod.fst μ (P : Measure ℝ) from ⟨measurable_fst,h₁⟩).integrable_comp_of_integrable hP
  have hQI : Integrable (fun p : ℝ × ℝ ↦ p.2) μ :=
    (show MeasurePreserving Prod.snd μ (Q : Measure ℝ) from ⟨measurable_snd,h₂⟩).integrable_comp_of_integrable hQ
  have hFI : Integrable F μ := ((integrable_const d).add hPI).add hQI
  refine ⟨?_,?_⟩
  · change Integrable id (μ.map F)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable]
    exact hFI
  · change (∫ t, id t ∂μ.map F) = _
    rw [integral_map hF.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ p, (d+p.1)+p.2 ∂μ) = _
    have hAdd : (∫ p : ℝ × ℝ, d+p.1+p.2 ∂μ) =
        (∫ p : ℝ × ℝ, d+p.1 ∂μ)+∫ p : ℝ × ℝ, p.2 ∂μ :=
      integral_add ((integrable_const d).add hPI) hQI
    have hAdd' : (∫ p : ℝ × ℝ, d+p.1 ∂μ) = (∫ _p : ℝ × ℝ, d ∂μ)+∫ p : ℝ × ℝ, p.1 ∂μ :=
      integral_add (integrable_const d) hPI
    rw [hAdd,hAdd',integral_const,probReal_univ,one_smul]
    have hP' := integral_map (μ:=μ) measurable_fst.aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    have hQ' := integral_map (μ:=μ) measurable_snd.aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    rw [h₁] at hP'
    rw [h₂] at hQ'
    exact congrArg₂ (fun x y : ℝ ↦ d+x+y) hP'.symm hQ'.symm

theorem integral_exp_neg_mul_independentRealSumWithShiftLaw (d u : ℝ)
    (P Q : ProbabilityMeasure ℝ) :
    (∫ t, Real.exp (-u*t) ∂(independentRealSumWithShiftLaw d P Q : Measure ℝ)) =
      Real.exp (-u*d)*((∫ x, Real.exp (-u*x) ∂(P : Measure ℝ))*
        (∫ x, Real.exp (-u*x) ∂(Q : Measure ℝ))) := by
  let F (p : ℝ × ℝ) := d+p.1+p.2
  let E (x : ℝ) := Real.exp (-u*x)
  let μ := (P : Measure ℝ).prod (Q : Measure ℝ)
  have hF : Measurable F := (measurable_fst.const_add _).add measurable_snd
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  change (∫ t, E t ∂μ.map F) = E d*((∫ x, E x ∂(P : Measure ℝ))*(∫ x, E x ∂(Q : Measure ℝ)))
  rw [integral_map hF.aemeasurable hE.aestronglyMeasurable]
  have h (p : ℝ × ℝ) : E (F p) = E d*(E p.1*E p.2) := by unfold E F; rw [mul_add,mul_add,Real.exp_add,Real.exp_add,mul_assoc]
  change (∫ p, E (F p) ∂μ) = _
  simp_rw [h,integral_const_mul]
  rw [integral_prod_mul]

end NHBandPoisson
