module

public import NHBandPoisson.CrossoverArcMeshQuadrature

/-! The left endpoint rule for a bounded function whose jumps have
zero interval measure. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

theorem integral_crossoverArcMeshSample_eq_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ→E) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤B) (n : ℕ) :
    (∫ x in (0:ℝ)..1,f (crossoverCausalNode n x))=
      (1/(n+1):ℝ) • ∑ j ∈ Finset.range (n+1),f (crossoverArcMeshTime n j) := by
  let a := crossoverArcMeshTime n
  let F (x : ℝ) := f (crossoverCausalNode n x)
  have hF : IntervalIntegrable F volume 0 1 := by
    apply (continuous_const (y:=B)).intervalIntegrable (μ:=volume) 0 1 |>.mono_fun'
      (hf.comp (measurable_crossoverCausalNode n)).aestronglyMeasurable
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
    exact hB _ (crossoverCausalNode_bounds n (Ioc_subset_Icc_self hx)).1
  have hCells (j : ℕ) (hj : j<n+1) : IntervalIntegrable F volume (a j) (a (j+1)) := by
    apply hF.mono_set
    rw [uIcc_of_le zero_le_one,uIcc_of_le (monotone_crossoverArcMeshTime n (Nat.le_succ j))]
    exact Icc_subset_Icc (crossoverArcMeshTime_mem n hj.le).1 (crossoverArcMeshTime_mem n hj).2
  have hSum := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=n+1) hCells
  change _=(∫ x in crossoverArcMeshTime n 0..crossoverArcMeshTime n (n+1),F x) at hSum
  rw [crossoverArcMeshTime_zero,crossoverArcMeshTime_end] at hSum
  change (∫ x in (0:ℝ)..1,F x)=_
  rw [← hSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hMono := monotone_crossoverArcMeshTime n (Nat.le_succ j)
  calc
    (∫ x in a j..a (j+1),F x) = ∫ _ in a j..a (j+1),f (a j) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hMono
      intro x hx
      change f (crossoverCausalNode n x)=f (a j)
      rw [crossoverCausalNode_eq_meshTime_of_mem (n:=n) (j:=j) ⟨hx.1.le,hx.2⟩]
    _ = _ := by
      rw [intervalIntegral.integral_const]
      congr 1
      exact crossoverArcMeshTime_sub n j

theorem tendsto_crossoverArcMeshLeftRule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ→E) (hf : Measurable f) {B : ℝ}
    (hB : ∀ x∈Icc (0:ℝ) 1, ‖f x‖≤B)
    (hCont : ∀ᵐ x ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt f x) :
    Tendsto (fun n : ℕ ↦ (1/(n+1):ℝ) • ∑ j ∈ Finset.range (n+1),f (crossoverArcMeshTime n j))
      atTop (𝓝 (∫ x in (0:ℝ)..1,f x)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F (n : ℕ) := f ∘ crossoverCausalNode n
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (hf.comp (measurable_crossoverCausalNode n)).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖≤B := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx
    exact hB _ (crossoverCausalNode_bounds n (Ioc_subset_Icc_self hx)).1
  have hPt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
    filter_upwards [hCont,ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with x hx hx'
    exact hx.tendsto.comp (tendsto_crossoverCausalNode (Ioc_subset_Icc_self hx'))
  have hLimit := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF (integrable_const B)
    hBound hPt
  have hEq (n : ℕ) : (∫ x,F n x ∂μ)=
      (1/(n+1):ℝ) • ∑ j ∈ Finset.range (n+1),f (crossoverArcMeshTime n j) := by
    rw [← integral_crossoverArcMeshSample_eq_sum f hf hB n,intervalIntegral.integral_of_le zero_le_one]
    rfl
  simp_rw [hEq] at hLimit
  rwa [intervalIntegral.integral_of_le zero_le_one]

end NHBandPoisson
