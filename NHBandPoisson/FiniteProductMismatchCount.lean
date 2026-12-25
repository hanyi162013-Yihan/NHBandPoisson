module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! In an independent array the expected number of coordinates
in a measurable mismatch event is the array length times its mass. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

noncomputable def finiteProductMismatchCount {L : ℕ} (A : Set X) (x : Fin L→X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ x i∈A)).card

omit [MeasurableSpace X] in
private theorem finiteProductMismatchCount_cast_eq_sum {L : ℕ} (A : Set X) (x : Fin L→X) :
    (finiteProductMismatchCount A x:ℝ≥0∞)=∑ i,A.indicator (fun _ ↦ (1:ℝ≥0∞)) (x i) := by
  classical
  unfold finiteProductMismatchCount
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i∈A <;> simp [h]

theorem lintegral_finiteProductMismatchCount (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (L : ℕ) :
    (∫⁻ x : Fin L→X,(finiteProductMismatchCount A x:ℝ≥0∞)
        ∂Measure.pi (fun _ : Fin L ↦ μ))=(L:ℝ≥0∞)*μ A := by
  classical
  let ν := Measure.pi (fun _ : Fin L ↦ μ)
  let f (i : Fin L) (x : Fin L→X) := A.indicator (fun _ ↦ (1:ℝ≥0∞)) (x i)
  have hFun (x : Fin L→X) : (finiteProductMismatchCount A x:ℝ≥0∞)=∑ i,f i x :=
    finiteProductMismatchCount_cast_eq_sum A x
  have hf (i : Fin L) : Measurable (f i) :=
    (measurable_const.indicator hA).comp (measurable_pi_apply i)
  have hRead (i : Fin L) : (∫⁻ x,f i x ∂ν)=μ A := by
    let e : (Fin L→X)→X := Function.eval i
    have he : MeasurePreserving e ν μ := measurePreserving_eval _ i
    have hInd : Measurable (A.indicator (fun _ : X ↦ (1:ℝ≥0∞))) := measurable_const.indicator hA
    have h := he.lintegral_comp hInd
    change (∫⁻ x,f i x ∂ν)=∫⁻ y,A.indicator (fun _ ↦ (1:ℝ≥0∞)) y ∂μ at h
    rw [h,lintegral_indicator hA,lintegral_const,one_mul,Measure.restrict_apply_univ]
  simp_rw [hFun]
  rw [lintegral_finsetSum _ (fun i _ ↦ hf i)]
  change (∑ i : Fin L,∫⁻ x,f i x ∂ν)=(L:ℝ≥0∞)*μ A
  simp only [hRead,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem measure_finiteProductMismatchCount_ge_le (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (L : ℕ) {B : ℝ≥0∞} (hB : B≠0) (hB' : B≠⊤) :
    (Measure.pi (fun _ : Fin L ↦ μ)) {x | B≤(finiteProductMismatchCount A x:ℝ≥0∞)}≤
      ((L:ℝ≥0∞)*μ A)/B := by
  classical
  let g (x : Fin L→X) := (finiteProductMismatchCount A x:ℝ≥0∞)
  have hEq (x : Fin L→X) : g x = ∑ i, A.indicator (fun _ ↦ (1:ℝ≥0∞)) (x i) :=
    finiteProductMismatchCount_cast_eq_sum A x
  have hM : Measurable g := by
    rw [funext hEq]
    exact Finset.measurable_sum _ (fun i _ ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply i))
  have h := meas_ge_le_lintegral_div (μ := Measure.pi (fun _ : Fin L ↦ μ))
    hM.aemeasurable hB hB'
  exact h.trans_eq (by rw [lintegral_finiteProductMismatchCount μ hA L])

end NHBandPoisson
