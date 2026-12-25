module

public import Mathlib.Probability.Moments.Variance

/-! The second moment of a sum of independent copies of a centered
score is its one-copy second moment times the number of copies. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem memLp_and_integral_sq_sum_pi_of_centered
    {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X→ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ) (hMean : (∫ x,f x ∂μ)=0) :
    let ν := Measure.pi (fun _ : I ↦ μ)
    let F (x : I→X) := ∑ i,f (x i)
    MemLp F 2 ν ∧ (∫ x,(F x)^2 ∂ν)=(Fintype.card I:ℝ)*(∫ x,(f x)^2 ∂μ) := by
  intro ν F
  let hE (i : I) : MeasurePreserving (Function.eval i) ν μ := measurePreserving_eval _ _
  have hL (i : I) : MemLp (fun x : I→X ↦ f (x i)) 2 ν := hLp.comp_measurePreserving (hE i)
  have hF : MemLp F 2 ν := by
    simpa only [F,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ hL i)
  have hM : (∫ x,F x ∂ν)=0 := by
    unfold F
    rw [integral_finsetSum _ (fun i _ ↦ (hL i).integrable (by norm_num : (1:ℝ≥0∞)≤2))]
    have h₁ (i : I) : (∫ x : I→X,f (x i) ∂ν)=0 := by
      have he := integral_map (hE i).aemeasurable hf.aestronglyMeasurable
      rw [(hE i).map_eq,hMean] at he
      exact he.symm
    simp_rw [h₁,Finset.sum_const_zero]
  have hVar : variance F ν=∑ _ : I,variance f μ := by
    have he : F=∑ i : I,fun x : I→X ↦ f (x i) := by funext x; simp only [F,Finset.sum_apply]
    rw [he]
    exact variance_sum_pi (μ:=fun _ : I ↦ μ) (X:=fun _ ↦ f) (fun _ ↦ hLp)
  rw [variance_eq_sub hF,hM,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hVar
  simp only [variance_eq_sub hLp,hMean,zero_pow (by decide : (2:ℕ)≠0),sub_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hVar
  exact ⟨hF,hVar⟩

end NHBandPoisson
