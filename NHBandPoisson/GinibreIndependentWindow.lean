module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Readouts of disjoint coordinate windows are independent. An odd
readout of sign-symmetric product coordinates has mean zero. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {I E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace E] [Zero E]

private def ginibreWindowFill (s : Finset I) (x : s → E) : I → E :=
  fun i ↦ if h : i∈s then x ⟨i,h⟩ else 0

omit [Fintype I] in
private theorem measurable_ginibreWindowFill (s : Finset I) :
    Measurable (ginibreWindowFill (E:=E) s) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold ginibreWindowFill
  by_cases h : i∈s
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

theorem indepFun_ginibreReadouts_of_disjoint_windows {μ : Measure E} [IsProbabilityMeasure μ]
    {F G : Type*} [MeasurableSpace F] [MeasurableSpace G]
    (s t : Finset I) (h : Disjoint s t) {f : (I → E) → F} {g : (I → E) → G}
    (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x y : I → E, (∀ i∈s, x i=y i) → f x=f y)
    (hG : ∀ x y : I → E, (∀ i∈t, x i=y i) → g x=g y) :
    IndepFun f g (Measure.pi (fun _ : I ↦ μ)) := by
  let P := Measure.pi (fun _ : I ↦ μ)
  let z (i : I) (x : I → E) := x i
  have hI : iIndepFun z P := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hInd := hI.indepFun_finset s t h (fun i ↦ measurable_pi_apply i)
  have heF : f ∘ ginibreWindowFill s ∘ (fun x (i : s) ↦ z i x)=f := by
    funext x
    apply hF
    intro i hi
    simp only [Function.comp_apply,ginibreWindowFill,dite_eq_left hi,z]
  have heG : g ∘ ginibreWindowFill t ∘ (fun x (i : t) ↦ z i x)=g := by
    funext x
    apply hG
    intro i hi
    simp only [Function.comp_apply,ginibreWindowFill,dite_eq_left hi,z]
  have he := hInd.comp (hf.comp (measurable_ginibreWindowFill s)) (hg.comp (measurable_ginibreWindowFill t))
  change IndepFun (f ∘ ginibreWindowFill s ∘ _) (g ∘ ginibreWindowFill t ∘ _) P at he
  rwa [heF,heG] at he

section Sign

variable [AddCommGroup E] [MeasurableNeg E]

omit [DecidableEq I] [Zero E] in
theorem integral_ginibreOddProductReadout_eq_zero {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun x : E ↦ -x) μ μ) (f : (I → E) → ℝ)
    (hF : ∀ x : I → E, f (-x)=-f x) :
    (∫ x, f x ∂Measure.pi (fun _ : I ↦ μ))=0 := by
  let P := Measure.pi (fun _ : I ↦ μ)
  have h : MeasurePreserving (fun x : I → E ↦ -x) P P :=
    measurePreserving_pi (fun _ : I ↦ μ) (fun _ : I ↦ μ) (fun _ ↦ hμ)
  have hEq := h.integral_comp (MeasurableEquiv.neg (I → E)).measurableEmbedding f
  simp_rw [hF,integral_neg] at hEq
  linarith only [hEq]

end Sign

end NHBandPoisson
