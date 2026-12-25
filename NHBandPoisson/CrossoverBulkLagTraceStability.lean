module

public import NHBandPoisson.CrossoverBulkQuadraticTraceLag
public import NHBandPoisson.SquareMomentComparison

/-! An approximation with small mean squared increment error
preserves quadratic lag averages uniformly around the cycle. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {F Ω : Type*} [Fintype F] [DecidableEq F] [MeasurableSpace Ω]
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 5600000 in
theorem integrable_and_integral_norm_sub_trace_mul_cyclicLag_le
    (μ : Measure Ω) (L L' R R' : Ω→J→M) (j : J)
    (hL : Measurable L) (hL' : Measurable L') (hR : Measurable R) (hR' : Measurable R')
    (hEL : Integrable (fun x ↦ ∑ i,‖L x i-L' x i‖^2) μ)
    (hER : Integrable (fun x ↦ ∑ i,‖R x i-R' x i‖^2) μ)
    (hSL : Integrable (fun x ↦ ∑ i,‖L' x i‖^2) μ)
    (hSR : Integrable (fun x ↦ ∑ i,‖R x i‖^2) μ) :
    let f (x : Ω) := (∑ i : J,(L x i*R x (i+j)).trace)-(∑ i : J,(L' x i*R' x (i+j)).trace)
    Integrable f μ ∧ (∫ x,‖f x‖ ∂μ)≤
      (Fintype.card F:ℝ)*(Real.sqrt (∫ x,∑ i,‖L x i-L' x i‖^2 ∂μ)*
        Real.sqrt (∫ x,∑ i,‖R x i‖^2 ∂μ)+
        Real.sqrt (∫ x,∑ i,‖L' x i‖^2 ∂μ)*Real.sqrt (∫ x,∑ i,‖R x i-R' x i‖^2 ∂μ)) := by
  intro f
  let W (T : Ω→J→M) (x : Ω) := Real.sqrt (∑ i,‖T x i‖^2)
  let P := W (fun x i ↦ L x i-L' x i)
  let Q := W (fun x i ↦ R x i-R' x i)
  let S := W L'
  let T := W R
  have hDet (U : Ω→J→M) (x : Ω) : W U x^2=∑ i,‖U x i‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW (U : Ω→J→M) (hU : Measurable U) (hI : Integrable (fun x ↦ ∑ i,‖U x i‖^2) μ) :
      MemLp (W U) 2 μ := by
    have hM : Measurable (W U) := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hU).norm.pow_const 2)
    apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
    simpa only [hDet] using hI
  have hP : MemLp P 2 μ := hW _ (hL.sub hL') hEL
  have hQ : MemLp Q 2 μ := hW _ (hR.sub hR') hER
  have hS : MemLp S 2 μ := hW _ hL' hSL
  have hT : MemLp T 2 μ := hW _ hR hSR
  have hBound (x : Ω) : ‖f x‖≤(Fintype.card F:ℝ)*(P x*T x+S x*Q x) :=
    norm_sub_sum_trace_mul_cyclicLag_le (L x) (L' x) (R x) (R' x) j
  have hM (U V : Ω→J→M) (hU : Measurable U) (hV : Measurable V) :
      Measurable (fun x ↦ ∑ i : J,(U x i*V x (i+j)).trace) :=
    Finset.measurable_fun_sum _ fun i _ ↦ continuous_id.matrix_trace.measurable.comp
      (((measurable_pi_apply i).comp hU).mul ((measurable_pi_apply (i+j)).comp hV))
  have hF : Measurable f := (hM L R hL hR).sub (hM L' R' hL' hR')
  have hPT : Integrable (fun x ↦ P x*T x) μ := hP.integrable_mul hT
  have hSQ : Integrable (fun x ↦ S x*Q x) μ := hS.integrable_mul hQ
  have hUpper : Integrable (fun x ↦ (Fintype.card F:ℝ)*(P x*T x+S x*Q x)) μ :=
    (hPT.add hSQ).const_mul _
  have hI : Integrable f μ := hUpper.mono' hF.aestronglyMeasurable (ae_of_all _ hBound)
  refine ⟨hI,(integral_mono hI.norm hUpper hBound).trans ?_⟩
  rw [integral_const_mul,integral_add hPT hSQ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ := integral_mul_norm_le_sqrt_integral_sq hP hT
  have h₂ := integral_mul_norm_le_sqrt_integral_sq hS hQ
  have hPos (U : Ω→J→M) (x : Ω) : ‖W U x‖=W U x := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  change (∫ x,‖W (fun x i ↦ L x i-L' x i) x‖*‖W R x‖ ∂μ)≤_ at h₁
  change (∫ x,‖W L' x‖*‖W (fun x i ↦ R x i-R' x i) x‖ ∂μ)≤_ at h₂
  simp only [hPos,P,Q,S,T,hDet] at h₁ h₂
  exact add_le_add h₁ h₂

end NHBandPoisson
