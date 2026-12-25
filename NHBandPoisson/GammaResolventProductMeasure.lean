module

public import NHBandPoisson.IndependentGammaSeriesLaplace

/-! Three unit-scale gamma variables give a positive realization of
one linear resolvent and two squared resolvents. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

def unitGammaOneLaw : ProbabilityMeasure ℝ :=
  gammaProbabilityMeasure 1 1 (by norm_num) (by norm_num)

def unitGammaTwoLaw : ProbabilityMeasure ℝ :=
  gammaProbabilityMeasure 2 1 (by norm_num) (by norm_num)

def gammaResolventProductMeasure : Measure (ℝ × (ℝ × ℝ)) :=
  (unitGammaOneLaw : Measure ℝ).prod ((unitGammaTwoLaw : Measure ℝ).prod (unitGammaTwoLaw : Measure ℝ))

instance isProbabilityMeasure_gammaResolventProductMeasure : IsProbabilityMeasure gammaResolventProductMeasure :=
  inferInstanceAs (IsProbabilityMeasure
    ((unitGammaOneLaw : Measure ℝ).prod ((unitGammaTwoLaw : Measure ℝ).prod (unitGammaTwoLaw : Measure ℝ))))

private theorem gammaResolventProductMeasure_proj :
    MeasurePreserving (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) gammaResolventProductMeasure (unitGammaOneLaw : Measure ℝ) ∧
    MeasurePreserving (fun z : ℝ × (ℝ × ℝ) ↦ z.2.1) gammaResolventProductMeasure (unitGammaTwoLaw : Measure ℝ) ∧
    MeasurePreserving (fun z : ℝ × (ℝ × ℝ) ↦ z.2.2) gammaResolventProductMeasure (unitGammaTwoLaw : Measure ℝ) := by
  let ν := (unitGammaTwoLaw : Measure ℝ).prod (unitGammaTwoLaw : Measure ℝ)
  have hS : MeasurePreserving (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) gammaResolventProductMeasure ν :=
    ⟨measurable_snd,by unfold gammaResolventProductMeasure ν; rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have hF : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ν (unitGammaTwoLaw : Measure ℝ) :=
    ⟨measurable_fst,by unfold ν; rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hS' : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) ν (unitGammaTwoLaw : Measure ℝ) :=
    ⟨measurable_snd,by unfold ν; rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact ⟨⟨measurable_fst,by unfold gammaResolventProductMeasure; rw [Measure.map_fst_prod,measure_univ,one_smul]⟩,
    hF.comp hS,hS'.comp hS⟩

theorem ae_gammaResolventProductMeasure_nonneg :
    ∀ᵐ z ∂gammaResolventProductMeasure, 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := gammaResolventProductMeasure_proj
  have hγ₁ : ∀ᵐ x ∂(unitGammaOneLaw : Measure ℝ), 0 ≤ x := ae_realShapeGamma_nonneg _ _
  have hγ₂ : ∀ᵐ x ∂(unitGammaTwoLaw : Measure ℝ), 0 ≤ x := ae_realShapeGamma_nonneg _ _
  filter_upwards [h₁.quasiMeasurePreserving.ae hγ₁,h₂.quasiMeasurePreserving.ae hγ₂,
    h₃.quasiMeasurePreserving.ae hγ₂] with z hz₁ hz₂ hz₃
  exact ⟨hz₁,hz₂,hz₃⟩

theorem integrable_and_integral_gammaResolventProduct_value (a b c : ℝ) :
    let Z (p : ℝ × (ℝ × ℝ)) := a*p.1+b*p.2.1+c*p.2.2
    Integrable Z gammaResolventProductMeasure ∧
      (∫ p, Z p ∂gammaResolventProductMeasure) = a+2*b+2*c := by
  intro Z
  obtain ⟨h₁,h₂,h₃⟩ := gammaResolventProductMeasure_proj
  have hI₁ : Integrable id (unitGammaOneLaw : Measure ℝ) := integrable_id_gammaProbabilityMeasure (by norm_num) (by norm_num)
  have hI₂ : Integrable id (unitGammaTwoLaw : Measure ℝ) := integrable_id_gammaProbabilityMeasure (by norm_num) (by norm_num)
  have hF₁ : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ p.1) gammaResolventProductMeasure := h₁.integrable_comp_of_integrable hI₁
  have hF₂ : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) gammaResolventProductMeasure := h₂.integrable_comp_of_integrable hI₂
  have hF₃ : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) gammaResolventProductMeasure := h₃.integrable_comp_of_integrable hI₂
  have hE₁ : (∫ x, x ∂(unitGammaOneLaw : Measure ℝ)) = 1 := by
    simpa only [unitGammaOneLaw,one_mul] using (integral_id_gammaProbabilityMeasure (a:=1) (θ:=1) (by norm_num) (by norm_num))
  have hE₂ : (∫ x, x ∂(unitGammaTwoLaw : Measure ℝ)) = 2 := by
    simpa only [unitGammaTwoLaw,mul_one] using (integral_id_gammaProbabilityMeasure (a:=2) (θ:=1) (by norm_num) (by norm_num))
  have hMean {R : Measure ℝ} {F : ℝ × (ℝ × ℝ) → ℝ} (hF : MeasurePreserving F gammaResolventProductMeasure R) :
      (∫ p, F p ∂gammaResolventProductMeasure) = ∫ x, x ∂R := by
    have h := integral_map (μ:=gammaResolventProductMeasure) hF.measurable.aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
    rw [hF.map_eq] at h
    exact h.symm
  have hM₁ := (hMean h₁).trans hE₁
  have hM₂ := (hMean h₂).trans hE₂
  have hM₃ := (hMean h₃).trans hE₂
  have hA := hF₁.const_mul a
  have hB := hF₂.const_mul b
  have hC := hF₃.const_mul c
  refine ⟨(hA.add hB).add hC,?_⟩
  have hE := integral_add (hA.add hB) hC
  have hE' := integral_add hA hB
  change (∫ p, Z p ∂gammaResolventProductMeasure) =
    (∫ p : ℝ × (ℝ × ℝ), a*p.1+b*p.2.1 ∂gammaResolventProductMeasure)+
      ∫ p : ℝ × (ℝ × ℝ), c*p.2.2 ∂gammaResolventProductMeasure at hE
  change (∫ p : ℝ × (ℝ × ℝ), a*p.1+b*p.2.1 ∂gammaResolventProductMeasure) =
    (∫ p : ℝ × (ℝ × ℝ), a*p.1 ∂gammaResolventProductMeasure)+
      ∫ p : ℝ × (ℝ × ℝ), b*p.2.1 ∂gammaResolventProductMeasure at hE'
  rw [hE,hE',integral_const_mul,integral_const_mul,integral_const_mul,hM₁,hM₂,hM₃]
  ring

theorem integral_exp_neg_gammaResolventProduct_value
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ p : ℝ × (ℝ × ℝ), Real.exp (-(a*p.1+b*p.2.1+c*p.2.2)) ∂gammaResolventProductMeasure) =
      (1+a)⁻¹*((1+b)^2)⁻¹*((1+c)^2)⁻¹ := by
  let Ea (x : ℝ) := Real.exp (-a*x)
  let Eb (x : ℝ) := Real.exp (-b*x)
  let Ec (x : ℝ) := Real.exp (-c*x)
  have h₁ : (∫ x, Ea x ∂(unitGammaOneLaw : Measure ℝ)) = (1+a)⁻¹ := by
    have h := integral_exp_neg_mul_realShapeGamma_scale (a:=1) (θ:=1) (u:=a)
      (by norm_num) (by norm_num) ha
    change (∫ x, Ea x ∂(unitGammaOneLaw : Measure ℝ)) = _ at h
    rw [h,mul_one,neg_mul,one_mul,Real.exp_neg,Real.exp_log (by positivity)]
  have h₂ (v : ℝ) (hv : 0 ≤ v) :
      (∫ x, Real.exp (-v*x) ∂(unitGammaTwoLaw : Measure ℝ)) = ((1+v)^2)⁻¹ := by
    have h := integral_exp_neg_mul_realShapeGamma_scale (a:=2) (θ:=1) (u:=v)
      (by norm_num) (by norm_num) hv
    change (∫ x, Real.exp (-v*x) ∂(unitGammaTwoLaw : Measure ℝ)) = _ at h
    rw [h,mul_one,neg_mul,Real.exp_neg,show (2:ℝ)=((2:ℕ):ℝ) from rfl,
      Real.exp_nat_mul,Real.exp_log (by positivity)]
  have he (p : ℝ × (ℝ × ℝ)) : Real.exp (-(a*p.1+b*p.2.1+c*p.2.2)) = Ea p.1*(Eb p.2.1*Ec p.2.2) := by
    unfold Ea Eb Ec
    rw [neg_add,neg_add,Real.exp_add,Real.exp_add,mul_assoc,neg_mul,neg_mul,neg_mul]
  simp_rw [he]
  unfold gammaResolventProductMeasure
  have hOut := integral_prod_mul (μ:=(unitGammaOneLaw : Measure ℝ))
    (ν:=(unitGammaTwoLaw : Measure ℝ).prod (unitGammaTwoLaw : Measure ℝ)) Ea
    (fun p : ℝ × ℝ ↦ Eb p.1*Ec p.2)
  have hIn := integral_prod_mul (μ:=(unitGammaTwoLaw : Measure ℝ)) (ν:=(unitGammaTwoLaw : Measure ℝ)) Eb Ec
  rw [hOut,hIn,h₁]
  change (1+a)⁻¹*((∫ x, Real.exp (-b*x) ∂(unitGammaTwoLaw : Measure ℝ))*
    (∫ x, Real.exp (-c*x) ∂(unitGammaTwoLaw : Measure ℝ))) = _
  rw [h₂ b hb,h₂ c hc,mul_assoc]

end NHBandPoisson
