module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Real Laplace transforms on the rays of a dense set of frequencies
determine a finite measure. The one-dimensional analytic continuation is
applied before taking closures in the frequency space. -/

public noncomputable section

open Complex MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace NHBandPoisson

theorem measure_eq_of_dense_laplace_rays {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≠ 0) (hν : ν ≠ 0)
    {s : Set E} (hs : Dense s)
    (h : ∀ b ∈ s, ∀ t : ℝ, t ≠ 0 →
      Integrable (fun x ↦ Real.exp (t*⟪x,b⟫)) μ ∧
      Integrable (fun x ↦ Real.exp (t*⟪x,b⟫)) ν ∧
      (∫ x, Real.exp (t*⟪x,b⟫) ∂μ) = ∫ x, Real.exp (t*⟪x,b⟫) ∂ν) : μ = ν := by
  have hChar (b : E) (hb : b ∈ s) : charFun μ b = charFun ν b := by
    let X (x : E) := ⟪x,b⟫
    have hF (t : ℝ) : Integrable (fun x ↦ Real.exp (t*X x)) μ ∧
        Integrable (fun x ↦ Real.exp (t*X x)) ν := by
      by_cases ht : t=0
      · subst t
        simp
      · exact ⟨(h b hb t ht).1,(h b hb t ht).2.1⟩
    have hM₁ := continuous_mgf (fun t ↦ (hF t).1)
    have hM₂ := continuous_mgf (fun t ↦ (hF t).2)
    have hM : mgf X μ = mgf X ν := by
      let A := {t : ℝ | mgf X μ t = mgf X ν t}
      have hClosed : IsClosed A := isClosed_eq hM₁ hM₂
      have hSub : ({0}ᶜ : Set ℝ) ⊆ A := fun t ht ↦ (h b hb t ht).2.2
      have H := closure_minimal hSub hClosed
      rw [(dense_compl_singleton (0:ℝ)).closure_eq] at H
      exact funext fun t ↦ H (mem_univ t)
    have hExp : integrableExpSet X μ = Set.univ :=
      eq_univ_of_forall fun t ↦ (hF t).1
    have hMGF := eqOn_complexMGF_of_mgf' hM (by simp only [hμ,hν])
    have hI : re I ∈ interior (integrableExpSet X μ) := by rw [hExp,interior_univ]; trivial
    have H := hMGF (x := I) hI
    simpa only [complexMGF,charFun,X,mul_comm I] using H
  apply Measure.ext_of_charFun
  let A := {b : E | charFun μ b = charFun ν b}
  have hClosed : IsClosed A := isClosed_eq (continuous_charFun (μ := μ)) (continuous_charFun (μ := ν))
  have hSub := closure_minimal (show s ⊆ A from fun b hb ↦ hChar b hb) hClosed
  rw [hs.closure_eq] at hSub
  exact funext fun b ↦ hSub (mem_univ b)

end NHBandPoisson
