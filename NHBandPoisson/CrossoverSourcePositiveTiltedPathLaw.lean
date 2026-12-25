module

public import NHBandPoisson.CrossoverSourcePositiveTrueShiftedNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A nonnegative translated likelihood with positive finite mass defines the
positive marginal law needed in bounded joint source tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

def crossoverSourcePositiveTiltProbability {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (w : A→ℝ) (hw₀ : ∀ x,0≤w x) (hI : Integrable w ν)
    (hPos : 0<∫ x,w x ∂ν) : ProbabilityMeasure A := by
  let z := ∫ x,w x ∂ν
  let v (x : A) := w x/z
  refine ⟨ν.withDensity (fun x ↦ ENNReal.ofReal (v x)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.div_const z)
      (.of_forall fun x ↦ div_nonneg (hw₀ x) hPos.le)]
  have h : (∫ x,v x ∂ν)=1 := by
    rw [show v=(fun x ↦ w x/z) from rfl,integral_div,div_self hPos.ne']
  rw [h,ENNReal.ofReal_one]

theorem integral_crossoverSourcePositiveTiltProbability_map
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) (w : A→ℝ) (hw : Measurable w) (hw₀ : ∀ x,0≤w x)
    (hI : Integrable w ν) (hPos : 0<∫ x,w x ∂ν)
    (p : A→X) (hp : Measurable p) (f : X→ℂ) (hf : Measurable f) :
    (∫ x,f x ∂((crossoverSourcePositiveTiltProbability ν w hw₀ hI hPos).map p:Measure X))=
      (∫ y,(w y:ℂ)*f (p y) ∂ν)/((∫ y,w y ∂ν:ℝ):ℂ) := by
  let z := ∫ y,w y ∂ν
  change (∫ x,f x ∂((ν.withDensity fun x ↦ ENNReal.ofReal (w x/z)).map p))=_
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hw.div_const z).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (ENNReal.ofReal (w x/z)).toReal • f (p x)=(w x:ℂ)*f (p x)/(z:ℂ)
  rw [ENNReal.toReal_ofReal (div_nonneg (hw₀ x) hPos.le),Complex.real_smul,Complex.ofReal_div]
  change (w x:ℂ)/(z:ℂ)*f (p x)=(w x:ℂ)*f (p x)/(z:ℂ)
  ring

theorem exists_tendsto_crossoverSourcePositive_tiltedPathLaw
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) (p : ∀ n,Ω n→X) (hp : ∀ n,Measurable (p n))
    (w : ∀ n,Ω n→ℝ) (hw : ∀ n,Measurable (w n)) (hw₀ : ∀ n x,0≤w n x)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ 0<∫ y,w n y ∂ν n)
    (ν₀ : Measure X) (w₀ : X→ℝ) (hwLim : Measurable w₀) (hwLim₀ : ∀ x,0≤w₀ x)
    (hILim : Integrable w₀ ν₀) (hPos : 0<∫ y,w₀ y ∂ν₀)
    (hTest : ∀ f : X→ᵇℂ, Tendsto
      (fun n ↦ (∫ y,(w n y:ℂ)*f (p n y) ∂ν n)/((∫ y,w n y ∂ν n:ℝ):ℂ)) atTop
      (𝓝 ((∫ y,(w₀ y:ℂ)*f y ∂ν₀)/((∫ y,w₀ y ∂ν₀:ℝ):ℂ)))) :
    ∃ (P : ℕ→ProbabilityMeasure X) (P₀ : ProbabilityMeasure X),
      (∀ᶠ n in atTop,∀ f : X→ℂ,Measurable f →
        (∫ x,f x ∂(P n:Measure X))=
          (∫ y,(w n y:ℂ)*f (p n y) ∂ν n)/((∫ y,w n y ∂ν n:ℝ):ℂ)) ∧
      (∀ f : X→ℂ,Measurable f → (∫ x,f x ∂(P₀:Measure X))=
        (∫ y,(w₀ y:ℂ)*f y ∂ν₀)/((∫ y,w₀ y ∂ν₀:ℝ):ℂ)) ∧
      Tendsto P atTop (𝓝 P₀) := by
  classical
  let P₀ := crossoverSourcePositiveTiltProbability ν₀ w₀ hwLim₀ hILim hPos
  let P (n : ℕ) : ProbabilityMeasure X :=
    if h : Integrable (w n) (ν n) ∧ 0<∫ y,w n y ∂ν n then
      (crossoverSourcePositiveTiltProbability (ν n) (w n) (hw₀ n) h.1 h.2).map (p n)
    else P₀
  have hP : ∀ᶠ n in atTop,∀ f : X→ℂ,Measurable f →
      (∫ x,f x ∂(P n:Measure X))=
        (∫ y,(w n y:ℂ)*f (p n y) ∂ν n)/((∫ y,w n y ∂ν n:ℝ):ℂ) := by
    filter_upwards [hI] with n hn f hf
    dsimp [P]
    rw [dite_eq_left hn]
    exact integral_crossoverSourcePositiveTiltProbability_map (ν n) (w n) (hw n) (hw₀ n)
      hn.1 hn.2 (p n) (hp n) f hf
  have hP₀ (f : X→ℂ) (hf : Measurable f) : (∫ x,f x ∂(P₀:Measure X))=
      (∫ y,(w₀ y:ℂ)*f y ∂ν₀)/((∫ y,w₀ y ∂ν₀:ℝ):ℂ) := by
    simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_id,id_eq] using
      integral_crossoverSourcePositiveTiltProbability_map ν₀ w₀ hwLim hwLim₀
        hILim hPos id measurable_id f hf
  refine ⟨P,P₀,hP,hP₀,(ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr ?_⟩
  intro f
  rw [hP₀ f f.continuous.measurable]
  exact (hTest f).congr' (hP.mono fun n h ↦ (h f f.continuous.measurable).symm)

end NHBandPoisson
