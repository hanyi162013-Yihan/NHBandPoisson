module

public import NHBandPoisson.DiagonalDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Product measures allow an exponential weight on the number of failed radial sites. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [MeasurableSpace X]

/-- One-site penalty weight for the event in which the radius leaves its prescribed chart. -/
def ginibreFailureWeight (B : Set X) (a : ℝ≥0∞) : X → ℝ≥0∞ := by
  classical
  exact B.piecewise (fun _ ↦ a) (fun _ ↦ 1)

theorem measurable_ginibreFailureWeight {B : Set X} (hB : MeasurableSet B) (a : ℝ≥0∞) :
    Measurable (ginibreFailureWeight B a) := by
  classical
  exact measurable_const.piecewise hB measurable_const

private theorem lintegral_ginibreFailureWeight_le (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Set X} (hB : MeasurableSet B) (a : ℝ≥0∞) :
    ∫⁻ x, ginibreFailureWeight B a x ∂μ ≤ 1+a*μ B := by
  have h : ginibreFailureWeight B a ≤ fun x ↦ 1+B.indicator (fun _ ↦ a) x := by
    intro x
    by_cases hx : x∈B <;> simp [ginibreFailureWeight,Set.piecewise,hx]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_one,measure_univ,lintegral_indicator hB,
    setLIntegral_const]

set_option maxHeartbeats 2300000 in
/-- A union bound weighted by a product of penalties at failed sites. -/
theorem lintegral_pi_ginibreFailureWeight_union_le (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Set X} (hB : MeasurableSet B) (a : ℝ≥0∞) :
    (∫⁻ x : I → X, {x : I → X | ∃ i, x i∈B}.indicator
      (fun x ↦ ∏ i, ginibreFailureWeight B a (x i)) x
      ∂Measure.pi (fun _ : I ↦ μ)) ≤
      (Fintype.card I:ℝ≥0∞)*(a*μ B*(1+a*μ B)^(Fintype.card I-1)) := by
  classical
  let _ : MeasureSpace X := ⟨μ⟩
  let _ : IsProbabilityMeasure (volume : Measure X) := inferInstanceAs (IsProbabilityMeasure μ)
  let μI := Measure.pi (fun _ : I ↦ μ)
  let f := ginibreFailureWeight B a
  let G (i j : I) (x : X) := if j=i then B.indicator f x else f x
  have hG (i j : I) : Measurable (G i j) := by
    unfold G
    by_cases h : j=i
    · simpa only [ite_eq_left h] using (measurable_ginibreFailureWeight hB a).indicator hB
    · simpa only [ite_eq_right h] using measurable_ginibreFailureWeight hB a
  have hPoint (x : I → X) :
      {x : I → X | ∃ i, x i∈B}.indicator (fun x ↦ ∏ i, f (x i)) x ≤
        ∑ i, ∏ j, G i j (x j) := by
    by_cases hx : x∈{x : I → X | ∃ i, x i∈B}
    · obtain ⟨i,hi⟩ := hx
      rw [indicator_of_mem (show x∈{x : I → X | ∃ i, x i∈B} from ⟨i,hi⟩)]
      calc
        _ = ∏ j, G i j (x j) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases h : j=i
          · subst j
            simp [G,hi]
          · simp [G,h]
        _ ≤ _ := Finset.single_le_sum (f:=fun i ↦ ∏ j, G i j (x j))
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hBound (i : I) :
      (∫⁻ x : I → X, ∏ j, G i j (x j) ∂μI) ≤ a*μ B*(1+a*μ B)^(Fintype.card I-1) := by
    change (∫⁻ x : I → X, ∏ j, G i j (x j)) ≤ _
    rw [lintegral_pi_prod (G i) (hG i)]
    let c (j : I) := if j=i then a*μ B else 1+a*μ B
    have hI (j : I) : (∫⁻ x, G i j x ∂μ) ≤ c j := by
      by_cases hij : j=i
      · subst j
        have hF : B.indicator f = B.indicator (fun _ ↦ a) := by
          funext x
          by_cases hx : x∈B <;> simp [f,ginibreFailureWeight,Set.piecewise,hx]
        simp only [G,c,ite_eq_left rfl,hF]
        rw [lintegral_indicator hB,setLIntegral_const]
      · simpa only [G,c,ite_eq_right hij,f] using lintegral_ginibreFailureWeight_le μ hB a
    refine (Finset.prod_le_prod (fun j _ ↦ hI j)).trans_eq ?_
    rw [← Finset.prod_erase_mul Finset.univ c (Finset.mem_univ i)]
    have hc : (∏ j ∈ (Finset.univ : Finset I).erase i, c j) =
        (1+a*μ B)^(Fintype.card I-1) := by
      calc
        _ = ∏ _j ∈ (Finset.univ : Finset I).erase i, (1+a*μ B) := by
          exact Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
        _ = _ := by rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    simp only [hc,c,ite_true,mul_comm]
  change (∫⁻ x : I → X, {x : I → X | ∃ i, x i∈B}.indicator (fun x ↦ ∏ i, f (x i)) x ∂μI) ≤ _
  calc
    _ ≤ ∫⁻ x : I → X, ∑ i, ∏ j, G i j (x j) ∂μI := lintegral_mono hPoint
    _ = ∑ i : I, ∫⁻ x : I → X, ∏ j, G i j (x j) ∂μI := by
      rw [lintegral_finsetSum]
      exact fun i _ ↦ Finset.measurable_prod _ (fun j _ ↦ (hG i j).comp (measurable_pi_apply j))
    _ ≤ ∑ _i : I, (a*μ B*(1+a*μ B)^(Fintype.card I-1)) := Finset.sum_le_sum fun i _ ↦ hBound i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
