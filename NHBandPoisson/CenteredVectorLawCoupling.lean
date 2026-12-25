module

public import NHBandPoisson.EuclideanWeakSecondMomentCoupling

/-! Centered square-integrable marginals give centered coordinate
differences under any coupling. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem centeredEuclideanLawCoupling_difference
    {P Q : ProbabilityMeasure (EuclideanSpace ℝ I)}
    {ν : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I)}
    (h₁ : MeasurePreserving Prod.fst ν (P : Measure (EuclideanSpace ℝ I)))
    (h₂ : MeasurePreserving Prod.snd ν (Q : Measure (EuclideanSpace ℝ I)))
    (hLp₁ : ∀ i : I, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (P : Measure (EuclideanSpace ℝ I)))
    (hLp₂ : ∀ i : I, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 (Q : Measure (EuclideanSpace ℝ I)))
    (hMean₁ : ∀ i : I, (∫ x : EuclideanSpace ℝ I, x i ∂(P : Measure (EuclideanSpace ℝ I))) = 0)
    (hMean₂ : ∀ i : I, (∫ x : EuclideanSpace ℝ I, x i ∂(Q : Measure (EuclideanSpace ℝ I))) = 0) :
    (∀ i : I, MemLp (fun x : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ x.2 i - x.1 i) 2 ν) ∧
    (∀ i : I, (∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I, x.2 i - x.1 i ∂ν) = 0) := by
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).mp (h₁.map_eq.symm ▸ inferInstance)
  have hD (i : I) : MemLp (fun x : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ x.2 i - x.1 i) 2 (ν) :=
    ((hLp₂ i).comp_measurePreserving h₂).sub
      ((hLp₁ i).comp_measurePreserving h₁)
  have hMean (i : I) : (∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I, x.2 i - x.1 i ∂ν) = 0 := by
    let e (x : (EuclideanSpace ℝ I)) := x i
    have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable
    have hA := (hLp₁ i).comp_measurePreserving h₁
    have hB := (hLp₂ i).comp_measurePreserving h₂
    have hE₁ := integral_map h₁.aemeasurable he.aestronglyMeasurable
    have hE₂ := integral_map h₂.aemeasurable he.aestronglyMeasurable
    rw [h₁.map_eq] at hE₁
    rw [h₂.map_eq] at hE₂
    change (∫ x : (EuclideanSpace ℝ I), x i ∂(P : Measure (EuclideanSpace ℝ I))) =
      ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I, x.1 i ∂ν at hE₁
    change (∫ x : (EuclideanSpace ℝ I), x i ∂(Q : Measure (EuclideanSpace ℝ I))) =
      ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I, x.2 i ∂ν at hE₂
    rw [hMean₁ i] at hE₁
    rw [hMean₂ i] at hE₂
    have hBI : Integrable (fun x : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ x.2 i) (ν) := hB.integrable (by norm_num)
    have hAI : Integrable (fun x : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ x.1 i) (ν) := hA.integrable (by norm_num)
    rw [integral_sub hBI hAI]
    exact sub_eq_zero.mpr (hE₂.symm.trans hE₁)
  exact ⟨hD, hMean⟩

end NHBandPoisson
