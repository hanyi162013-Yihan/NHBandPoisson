module

public import NHBandPoisson.CrossoverSchurWeightedSmallEvents

/-! Separate angular and positive moments bound the product of source
weights on the retained chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_crossoverRetainedSourcePair_fourth_le
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z) [SFinite μ] [SFinite ν] [SFinite κ]
    (E : Set (X×(Y×Z))) (S : Set Y)
    (hIn : ∀ᵐ p ∂μ.prod (ν.prod κ),p∈E → p.2.1∈S)
    (U : Y→ℂ) (P : Z→ℂ) (hU : Measurable U) (hP : Measurable P)
    {R J₀ K₀ J K : ℝ≥0∞} (hR : μ univ≤R)
    (hJ₀ : (ν.restrict S) univ≤J₀) (hK₀ : κ univ≤K₀)
    (hJ : (∫⁻ y in S,‖U y‖ₑ^4 ∂ν)≤J) (hK : (∫⁻ z,‖P z‖ₑ^4 ∂κ)≤K) :
    (∫⁻ p in E,ENNReal.ofReal (max 1 ‖U p.2.1‖*max 1 ‖P p.2.2‖)^4 ∂μ.prod (ν.prod κ))
      ≤R*((J₀+J)*(K₀+K)) := by
  let f (y : Y) := 1+‖U y‖ₑ^4
  let g (z : Z) := 1+‖P z‖ₑ^4
  have hf : Measurable f := measurable_const.add (hU.enorm.pow_const 4)
  have hg : Measurable g := measurable_const.add (hP.enorm.pow_const 4)
  have hMed (w : ℂ) : ENNReal.ofReal (max 1 ‖w‖)^4≤1+‖w‖ₑ^4 := by
    rcases le_total ‖w‖ (1:ℝ) with h|h
    · rw [max_eq_left h,ENNReal.ofReal_one,one_pow]
      exact le_self_add
    · rw [max_eq_right h,ofReal_norm]
      exact le_add_self
  have hρ : (μ.prod (ν.prod κ)).restrict E≤μ.prod ((ν.restrict S).prod κ) := by
    let S' : Set (X×(Y×Z)) := univ×ˢ(S×ˢuniv)
    have hIn' : E≤ᵐ[μ.prod (ν.prod κ)]S' :=
      hIn.mono fun p h hp ↦ ⟨mem_univ _,h hp,mem_univ _⟩
    refine (Measure.restrict_mono_ae hIn').trans_eq ?_
    unfold S'
    rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_univ]
  refine ((lintegral_mono' hρ le_rfl).trans (lintegral_mono (g:=fun p ↦ f p.2.1*g p.2.2) ?_)).trans ?_
  · intro p
    change ENNReal.ofReal (max 1 ‖U p.2.1‖ * max 1 ‖P p.2.2‖)^4 ≤ f p.2.1 * g p.2.2
    rw [ENNReal.ofReal_mul (by positivity),mul_pow]
    exact mul_le_mul' (hMed _) (hMed _)
  · have hJ₂ : (∫⁻ y,f y ∂ν.restrict S)≤J₀+J := by
      unfold f
      rw [lintegral_add_left measurable_const,lintegral_one]
      exact add_le_add hJ₀ hJ
    have hK₂ : (∫⁻ z,g z ∂κ)≤K₀+K := by
      unfold g
      rw [lintegral_add_left measurable_const,lintegral_one]
      exact add_le_add hK₀ hK
    let F (p : Y × Z) := f p.1 * g p.2
    have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      (∫⁻ p,f p.2.1*g p.2.2 ∂μ.prod ((ν.restrict S).prod κ)) =
          ∫⁻ _ : X, (∫⁻ yz,F yz ∂(ν.restrict S).prod κ) ∂μ :=
        lintegral_prod (fun p : X × (Y × Z) ↦ F p.2) (hF.comp measurable_snd).aemeasurable
      _ = μ univ * ((∫⁻ y,f y ∂ν.restrict S) * ∫⁻ z,g z ∂κ) := by
        rw [lintegral_const,mul_comm _ (μ univ)]
        exact congrArg (μ univ * ·) (lintegral_prod_mul hf.aemeasurable hg.aemeasurable)
      _ ≤ _ := mul_le_mul' hR (mul_le_mul' hJ₂ hK₂)

end NHBandPoisson
