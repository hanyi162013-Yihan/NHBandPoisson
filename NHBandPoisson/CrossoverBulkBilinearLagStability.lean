module

public import NHBandPoisson.CrossoverBulkPositiveBilinearLag

/-! Bilinear empirical lags are stable under squared-mean errors
in their two argument fields, uniformly in the cyclic shift. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "J" => Fin (l+1)

theorem norm_sum_bilinear_cyclicLag_le_cauchy (Q : E→ₗ[ℝ] E→ₗ[ℝ] ℂ)
    {C : ℝ} (hC : 0≤C) (hQ : ∀ x y,‖Q x y‖≤C*(‖x‖*‖y‖)) (L R : J→E) (j : J) :
    ‖∑ i : J,Q (L i) (R (i+j))‖≤
      C*(Real.sqrt (∑ i,‖L i‖^2)*Real.sqrt (∑ i,‖R i‖^2)) := by
  calc
    _ ≤ ∑ i : J,‖Q (L i) (R (i+j))‖ := norm_sum_le _ _
    _ ≤ ∑ i : J,C*(‖L i‖*‖R (i+j)‖) := Finset.sum_le_sum fun i _ ↦ hQ _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset J) (fun i ↦ ‖L i‖) (fun i ↦ ‖R (i+j)‖)
      have hShift : (∑ i : J,‖R (i+j)‖^2)=∑ i,‖R i‖^2 :=
        Equiv.sum_comp (Equiv.addRight j) (fun i ↦ ‖R i‖^2)
      rw [hShift] at h
      exact h

theorem norm_sub_sum_bilinear_cyclicLag_le (Q : E→ₗ[ℝ] E→ₗ[ℝ] ℂ)
    {C : ℝ} (hC : 0≤C) (hQ : ∀ x y,‖Q x y‖≤C*(‖x‖*‖y‖)) (L L' R R' : J→E) (j : J) :
    ‖(∑ i : J,Q (L i) (R (i+j)))-(∑ i : J,Q (L' i) (R' (i+j)))‖≤
      C*(Real.sqrt (∑ i,‖L i-L' i‖^2)*Real.sqrt (∑ i,‖R i‖^2)+
        Real.sqrt (∑ i,‖L' i‖^2)*Real.sqrt (∑ i,‖R i-R' i‖^2)) := by
  let A := ∑ i : J,Q (L i-L' i) (R (i+j))
  let D := ∑ i : J,Q (L' i) (R (i+j)-R' (i+j))
  have hEq : (∑ i : J,Q (L i) (R (i+j)))-(∑ i : J,Q (L' i) (R' (i+j)))=A+D := by
    simp only [A,D,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,LinearMap.map_sub,LinearMap.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  rw [hEq]
  exact (norm_add_le A D).trans ((add_le_add
    (norm_sum_bilinear_cyclicLag_le_cauchy Q hC hQ (fun i ↦ L i-L' i) R j)
    (norm_sum_bilinear_cyclicLag_le_cauchy Q hC hQ L' (fun i ↦ R i-R' i) j)).trans_eq (by ring))

private def crossoverBilinearContinuous [FiniteDimensional ℝ E] (Q : E→ₗ[ℝ] E→ₗ[ℝ] ℂ) :
    E→L[ℝ] E→L[ℝ] ℂ :=
  ((LinearMap.toContinuousLinearMap : (E→ₗ[ℝ] ℂ) ≃ₗ[ℝ] E→L[ℝ] ℂ).toLinearMap.comp Q).toContinuousLinearMap

theorem continuous_crossoverBilinear_eval [FiniteDimensional ℝ E] (Q : E→ₗ[ℝ] E→ₗ[ℝ] ℂ) :
    Continuous (fun z : E×E ↦ Q z.1 z.2) :=
  ((crossoverBilinearContinuous Q).continuous.comp continuous_fst).clm_apply continuous_snd

theorem exists_bound_crossoverBilinear_eval [FiniteDimensional ℝ E] (Q : E→ₗ[ℝ] E→ₗ[ℝ] ℂ) :
    ∃ C : ℝ,0≤C ∧ ∀ x y,‖Q x y‖≤C*(‖x‖*‖y‖) := by
  let T := crossoverBilinearContinuous Q
  refine ⟨‖T‖,norm_nonneg T,fun x y ↦ ?_⟩
  change ‖T x y‖≤_
  exact ((T x).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg y))).trans_eq
    (mul_assoc _ _ _)

set_option maxHeartbeats 5600000 in
theorem integrable_and_integral_norm_sub_bilinear_cyclicLag_le
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) (B : E→ₗ[ℝ] E→ₗ[ℝ] ℂ)
    {C : ℝ} (hC : 0≤C) (hB : ∀ x y,‖B x y‖≤C*(‖x‖*‖y‖))
    (L L' R R' : Ω→J→E) (j : J)
    (hL : Measurable L) (hL' : Measurable L') (hR : Measurable R) (hR' : Measurable R')
    (hEL : Integrable (fun x ↦ ∑ i,‖L x i-L' x i‖^2) μ)
    (hER : Integrable (fun x ↦ ∑ i,‖R x i-R' x i‖^2) μ)
    (hSL : Integrable (fun x ↦ ∑ i,‖L' x i‖^2) μ)
    (hSR : Integrable (fun x ↦ ∑ i,‖R x i‖^2) μ) :
    let f (x : Ω) := (∑ i : J,B (L x i) (R x (i+j)))-(∑ i : J,B (L' x i) (R' x (i+j)))
    Integrable f μ ∧ (∫ x,‖f x‖ ∂μ)≤
      C*(Real.sqrt (∫ x,∑ i,‖L x i-L' x i‖^2 ∂μ)*
        Real.sqrt (∫ x,∑ i,‖R x i‖^2 ∂μ)+
        Real.sqrt (∫ x,∑ i,‖L' x i‖^2 ∂μ)*Real.sqrt (∫ x,∑ i,‖R x i-R' x i‖^2 ∂μ)) := by
  intro f
  let W (T : Ω→J→E) (x : Ω) := Real.sqrt (∑ i,‖T x i‖^2)
  let P := W (fun x i ↦ L x i-L' x i)
  let Q := W (fun x i ↦ R x i-R' x i)
  let S := W L'
  let T := W R
  have hDet (U : Ω→J→E) (x : Ω) : W U x^2=∑ i,‖U x i‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hW (U : Ω→J→E) (hU : Measurable U) (hI : Integrable (fun x ↦ ∑ i,‖U x i‖^2) μ) :
      MemLp (W U) 2 μ := by
    have hM : Measurable (W U) := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hU).norm.pow_const 2)
    apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
    simpa only [hDet] using hI
  have hP : MemLp P 2 μ := hW _ (hL.sub hL') hEL
  have hQ : MemLp Q 2 μ := hW _ (hR.sub hR') hER
  have hS : MemLp S 2 μ := hW _ hL' hSL
  have hT : MemLp T 2 μ := hW _ hR hSR
  have hBound (x : Ω) : ‖f x‖≤C*(P x*T x+S x*Q x) :=
    norm_sub_sum_bilinear_cyclicLag_le B hC hB (L x) (L' x) (R x) (R' x) j
  have hM (U V : Ω→J→E) (hU : Measurable U) (hV : Measurable V) :
      Measurable (fun x ↦ ∑ i : J,B (U x i) (V x (i+j))) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (continuous_crossoverBilinear_eval B).measurable.comp
      (((measurable_pi_apply i).comp hU).prodMk ((measurable_pi_apply (i+j)).comp hV))
  have hF : Measurable f := (hM L R hL hR).sub (hM L' R' hL' hR')
  have hPT : Integrable (fun x ↦ P x*T x) μ := hP.integrable_mul hT
  have hSQ : Integrable (fun x ↦ S x*Q x) μ := hS.integrable_mul hQ
  have hUpper : Integrable (fun x ↦ C*(P x*T x+S x*Q x)) μ :=
    (hPT.add hSQ).const_mul _
  have hI : Integrable f μ := hUpper.mono' hF.aestronglyMeasurable (ae_of_all _ hBound)
  refine ⟨hI,(integral_mono hI.norm hUpper hBound).trans ?_⟩
  rw [integral_const_mul,integral_add hPT hSQ]
  apply mul_le_mul_of_nonneg_left _ hC
  have h₁ := integral_mul_norm_le_sqrt_integral_sq hP hT
  have h₂ := integral_mul_norm_le_sqrt_integral_sq hS hQ
  have hPos (U : Ω→J→E) (x : Ω) : ‖W U x‖=W U x := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  change (∫ x,‖W (fun x i ↦ L x i-L' x i) x‖*‖W R x‖ ∂μ)≤_ at h₁
  change (∫ x,‖W L' x‖*‖W (fun x i ↦ R x i-R' x i) x‖ ∂μ)≤_ at h₂
  simp only [hPos,P,Q,S,T,hDet] at h₁ h₂
  exact add_le_add h₁ h₂

end NHBandPoisson
