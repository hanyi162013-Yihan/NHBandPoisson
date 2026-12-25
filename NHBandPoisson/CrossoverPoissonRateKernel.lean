module

public import NHBandPoisson.CrossoverPoissonLocatedKernel
public import NHBandPoisson.PoissonCategoricalVariation

/-! Two conditional Poisson rates can be coupled by taking the same
counts at the smaller rate and adding independent residual counts. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def crossoverPoissonKernel (a : Ω → ℝ≥0) (ha : Measurable a) : Kernel Ω ℕ where
  toFun x := poissonMeasure (a x)
  measurable' := measurable_crossoverPoissonMeasure.comp ha

instance (a : Ω → ℝ≥0) (ha : Measurable a) : IsMarkovKernel (crossoverPoissonKernel a ha) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (poissonMeasure (a x)))

def commonPoissonCountReadout (p : ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1+p.2.1,p.1+p.2.2)

def crossoverPoissonRateKernel (a b : Ω → ℝ≥0) (ha : Measurable a) (hb : Measurable b) :
    Kernel Ω (ℕ × ℕ) :=
  let c x := min (a x) (b x)
  let hc : Measurable c := ha.min hb
  (crossoverPoissonKernel c hc ×ₖ
    (crossoverPoissonKernel (fun x ↦ a x-c x) (ha.sub hc) ×ₖ
      crossoverPoissonKernel (fun x ↦ b x-c x) (hb.sub hc))).map commonPoissonCountReadout

instance (a b : Ω → ℝ≥0) (ha : Measurable a) (hb : Measurable b) :
    IsMarkovKernel (crossoverPoissonRateKernel a b ha hb) :=
  Kernel.IsMarkovKernel.map _ Measurable.of_discrete

theorem crossoverPoissonRateKernel_spec
    (a b : Ω → ℝ≥0) (ha : Measurable a) (hb : Measurable b) (x : Ω) :
    let Γ := crossoverPoissonRateKernel a b ha hb x
    Γ.map Prod.fst = poissonMeasure (a x) ∧ Γ.map Prod.snd = poissonMeasure (b x) ∧
    Integrable (fun p ↦ |(p.1:ℝ)-(p.2:ℝ)|) Γ ∧
    (∫ p,|(p.1:ℝ)-(p.2:ℝ)| ∂Γ)≤|(a x:ℝ)-(b x:ℝ)| := by
  let c := min (a x) (b x)
  let U := poissonMeasure c
  let L := poissonMeasure (a x-c)
  let R := poissonMeasure (b x-c)
  let P := U.prod (L.prod R)
  let Γ := P.map commonPoissonCountReadout
  have hM : Measurable commonPoissonCountReadout := Measurable.of_discrete
  have hA : Measurable (fun p : ℕ × ℕ ↦ p.1+p.2) := Measurable.of_discrete
  have hEq : crossoverPoissonRateKernel a b ha hb x=Γ := by
    rw [crossoverPoissonRateKernel,Kernel.map_apply _ hM,Kernel.prod_apply,Kernel.prod_apply]
    rfl
  simp only [hEq]
  refine ⟨?_,?_,?_⟩
  · change (P.map commonPoissonCountReadout).map Prod.fst=_
    rw [Measure.map_map measurable_fst hM]
    change P.map ((fun p : ℕ×ℕ ↦ p.1+p.2) ∘ Prod.map id Prod.fst)=_
    rw [← Measure.map_map hA (measurable_id.prodMap measurable_fst)]
    unfold P
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst,Measure.map_id,
      (measurePreserving_fst (μ:=L) (ν:=R)).map_eq]
    change U ∗ L = _
    rw [poissonMeasure_conv_poissonMeasure,add_tsub_cancel_of_le (min_le_left _ _)]
  · change (P.map commonPoissonCountReadout).map Prod.snd=_
    rw [Measure.map_map measurable_snd hM]
    change P.map ((fun p : ℕ×ℕ ↦ p.1+p.2) ∘ Prod.map id Prod.snd)=_
    rw [← Measure.map_map hA (measurable_id.prodMap measurable_snd)]
    unfold P
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd,Measure.map_id,
      (measurePreserving_snd (μ:=L) (ν:=R)).map_eq]
    change U ∗ R = _
    rw [poissonMeasure_conv_poissonMeasure,add_tsub_cancel_of_le (min_le_right _ _)]
  let d (p : ℕ × ℕ) : ℝ := |(p.1:ℝ)-(p.2:ℝ)|
  let F (p : ℕ × (ℕ × ℕ)) : ℝ := (p.2.1:ℝ)+(p.2.2:ℝ)
  have hD : Measurable d := Measurable.of_discrete
  have hMP₁ : MeasurePreserving (fun p : ℕ × (ℕ × ℕ) ↦ p.2.1) P L :=
    (measurePreserving_fst (μ:=L) (ν:=R)).comp (measurePreserving_snd (μ:=U) (ν:=L.prod R))
  have hMP₂ : MeasurePreserving (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) P R :=
    (measurePreserving_snd (μ:=L) (ν:=R)).comp (measurePreserving_snd (μ:=U) (ν:=L.prod R))
  have hNat : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hI₁ : Integrable (fun p : ℕ × (ℕ × ℕ) ↦ (p.2.1:ℝ)) P := by
    apply (integrable_map_measure hNat.aestronglyMeasurable hMP₁.measurable.aemeasurable).mp
    rw [hMP₁.map_eq]
    exact integrable_poissonCount _
  have hI₂ : Integrable (fun p : ℕ × (ℕ × ℕ) ↦ (p.2.2:ℝ)) P := by
    apply (integrable_map_measure hNat.aestronglyMeasurable hMP₂.measurable.aemeasurable).mp
    rw [hMP₂.map_eq]
    exact integrable_poissonCount _
  have hFI : Integrable F P := hI₁.add hI₂
  have hB (p : ℕ × (ℕ × ℕ)) : d (commonPoissonCountReadout p)≤F p := by
    change |((p.1+p.2.1:ℕ):ℝ)-((p.1+p.2.2:ℕ):ℝ)|≤_
    push_cast
    rw [add_sub_add_left_eq_sub]
    have h₁ : 0≤(p.2.1:ℝ) := Nat.cast_nonneg _
    have h₂ : 0≤(p.2.2:ℝ) := Nat.cast_nonneg _
    simpa only [F,abs_of_nonneg h₁,abs_of_nonneg h₂] using abs_sub (p.2.1:ℝ) (p.2.2:ℝ)
  have hDI : Integrable (d ∘ commonPoissonCountReadout) P := by
    apply hFI.mono' (hD.comp hM).aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by simpa only [Function.comp_apply,Real.norm_eq_abs,d,abs_abs] using hB p
  refine ⟨(integrable_map_measure hD.aestronglyMeasurable hM.aemeasurable).mpr hDI,?_⟩
  change (∫ p,d p ∂Γ)≤_
  rw [integral_map hM.aemeasurable hD.aestronglyMeasurable]
  refine (integral_mono hDI hFI hB).trans_eq ?_
  have hLeft : (∫ p : ℕ × (ℕ × ℕ),(p.2.1:ℝ) ∂P)=(a x-c:ℝ≥0) := by
    have h := integral_map (μ:=P) hMP₁.measurable.aemeasurable hNat.aestronglyMeasurable
    rw [hMP₁.map_eq,integral_poissonCount] at h
    exact h.symm
  have hRight : (∫ p : ℕ × (ℕ × ℕ),(p.2.2:ℝ) ∂P)=(b x-c:ℝ≥0) := by
    have h := integral_map (μ:=P) hMP₂.measurable.aemeasurable hNat.aestronglyMeasurable
    rw [hMP₂.map_eq,integral_poissonCount] at h
    exact h.symm
  change (∫ p : ℕ × (ℕ × ℕ),(p.2.1:ℝ)+(p.2.2:ℝ) ∂P)=_
  rw [integral_add hI₁ hI₂,hLeft,hRight,NNReal.coe_sub (min_le_left _ _),NNReal.coe_sub (min_le_right _ _)]
  rcases le_total (a x) (b x) with h | h
  · rw [min_eq_left h,sub_self,zero_add,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (_:ℝ)≤_ from NNReal.coe_le_coe.mpr h))]
  · rw [min_eq_right h,sub_self,add_zero,abs_of_nonneg (sub_nonneg.mpr (show (_:ℝ)≤_ from NNReal.coe_le_coe.mpr h))]

end NHBandPoisson
