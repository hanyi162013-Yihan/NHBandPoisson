module

public import NHBandPoisson.CrossoverCenterAngularNonlinearDeterminant
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! Quadratic log energy controls both the nonlinear compact coordinate
energy and its real trace energy. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)

theorem measurable_crossoverCenterAngularChartMatrix {Ω : Type*} [MeasurableSpace Ω]
    {k l : ℕ} {Z : Ω→V[k,l]} (hZ : Measurable Z) :
    Measurable (fun z ↦ ginibreCyclicCoordinateMatrix (Z z)) :=
  measurable_pi_iff.mpr fun i ↦
    (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).measurable).comp hZ

set_option maxHeartbeats 5500000 in
theorem integral_crossoverCenterAngularChartEnergy_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {k l : ℕ}
    (Y : Ω→J[l]→M[k]) (hY : Measurable Y) (v : Ω→J[l]→ℝ)
    (hv : ∀ ω i, 0≤v ω i) {m A B : ℝ} (hm₀ : 0≤m) (hm : m<1) (hA : 0≤A)
    (hMem : ∀ ω i, ‖Y ω i‖≤A*ginibreGeometricMemory (finRotate (l+1)).symm m (v ω) i)
    (hI : Integrable (fun ω ↦ ∑ i,(v ω i)^2) ν)
    (hB : (∫ ω,∑ i,(v ω i)^2 ∂ν)≤B) :
    let K := (A/(1-m))^2*B
    (Integrable (fun ω ↦ ∑ i,‖Y ω i‖^2) ν ∧ (∫ ω,∑ i,‖Y ω i‖^2 ∂ν)≤K) ∧
    (Integrable (fun ω ↦ ∑ i,((Y ω i).trace.re)^2) ν ∧
      (∫ ω,∑ i,((Y ω i).trace.re)^2 ∂ν)≤(k:ℝ)^2*K) := by
  intro K
  let c := (A/(1-m))^2
  let f (ω : Ω) := ∑ i,‖Y ω i‖^2
  let g (ω : Ω) := ∑ i,((Y ω i).trace.re)^2
  have hNorm : Measurable (ginibreMatrixOperatorNorm : M[k]→ℝ) := by
    exact (show Continuous (ginibreMatrixOperatorNorm : M[k]→ℝ) from continuous_norm).measurable
  have hf : Measurable f := Finset.measurable_sum _ fun i _ ↦
    (hNorm.comp ((measurable_pi_apply i).comp hY)).pow_const (2:ℕ)
  have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦
    (((Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
      ((measurable_pi_apply i).comp hY)).pow_const (2:ℕ))
  have hf₀ (ω : Ω) : 0≤f ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg₀ (ω : Ω) : 0≤g ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfLe (ω : Ω) : f ω≤c*∑ i,(v ω i)^2 :=
    (sum_pow_ginibreGeometricMemory_bounds (finRotate (l+1)).symm hm₀ hm hA
      (fun i ↦ ‖Y ω i‖) (v ω) (fun _ ↦ norm_nonneg _) (hv ω) (hMem ω)).1
  have hfI : Integrable f ν := (hI.const_mul c).mono' hf.aestronglyMeasurable
    (ae_of_all ν fun ω ↦ by rw [Real.norm_of_nonneg (hf₀ ω)]; exact hfLe ω)
  have hfB : (∫ ω,f ω ∂ν)≤K := by
    refine (integral_mono hfI (hI.const_mul c) hfLe).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have hgLe (ω : Ω) : g ω≤(k:ℝ)^2*f ω := by
    unfold f g
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have ht : |(Y ω i).trace.re|≤(k:ℝ)*‖Y ω i‖ :=
      (Complex.abs_re_le_norm _).trans (norm_trace_le_card_mul_ginibreMatrixOperatorNorm _)
    rw [← mul_pow,← sq_abs ((Y ω i).trace.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hgI : Integrable g ν := (hfI.const_mul ((k:ℝ)^2)).mono' hg.aestronglyMeasurable
    (ae_of_all ν fun ω ↦ by rw [Real.norm_of_nonneg (hg₀ ω)]; exact hgLe ω)
  refine ⟨⟨hfI,hfB⟩,hgI,(integral_mono hgI (hfI.const_mul ((k:ℝ)^2)) hgLe).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hfB (sq_nonneg _)

end NHBandPoisson
