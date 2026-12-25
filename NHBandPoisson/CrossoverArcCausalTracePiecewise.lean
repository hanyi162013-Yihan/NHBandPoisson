module

public import NHBandPoisson.CrossoverArcCausalTraceFormula
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! The causal trace comparison across an arc cutoff uses only the
differential equation off its countably many discontinuities. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem det_crossoverArcBipartiteSolution_eq_one_off_countable
    (r s : ℂ) (p q : ℝ→ℂ) (Φ : ℝ→M) (h₀ : Φ 0=1)
    {S : Set ℝ} (hS : S.Countable) (hC : ContinuousOn Φ (Icc 0 1))
    (hΦ : ∀ t∈Ioo (0:ℝ) 1 \ S, HasDerivAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) t) :
    (Φ 1).det=1 := by
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) :
      HasDerivAt (fun u ↦ (Φ u).det) 0 t := by
    exact (hasDerivWithinAt_det_crossoverArcBipartiteSolution_zero r s p q Φ univ t
      (hΦ t ht).hasDerivWithinAt).hasDerivAt (Filter.univ_mem)
  have hc : ContinuousOn (fun t ↦ (Φ t).det) (Icc 0 1) :=
    continuous_id.matrix_det.comp_continuousOn hC
  have h := integral_eq_of_hasDerivAt_off_countable_of_le _ _ zero_le_one hS hc hd
    (intervalIntegrable_const (c:=(0:ℂ)))
  rw [intervalIntegral.integral_zero, h₀, Matrix.det_one] at h
  exact sub_eq_zero.mp h.symm

theorem crossoverArcBipartiteResponse_det_trace_off_countable
    (r s : ℂ) (p q : ℝ→ℂ) (Φ : ℝ→M) (h₀ : Φ 0=1)
    {S : Set ℝ} (hS : S.Countable) (hC : ContinuousOn Φ (Icc 0 1))
    (hΦ : ∀ t∈Ioo (0:ℝ) 1 \ S, HasDerivAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) t)
    (hIntegrable : IntervalIntegrable (fun t ↦ Matrix.diagonal ![p t,q t]*Φ t) volume 0 1) :
    r*s*(∫ t in (0:ℝ)..1, Matrix.diagonal ![p t,q t]*Φ t).det=(Φ 1).trace-2 := by
  let A := crossoverArcBipartiteCoupling r s
  let E (t : ℝ) : M := Matrix.diagonal ![p t,q t]
  let L : M→L[ℝ]M :=
    ({ toFun := fun Y ↦ A*Y
       map_add' := Matrix.mul_add A
       map_smul' := fun r Y ↦ by simp } : M→ₗ[ℝ]M).toContinuousLinearMap
  have hD (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) :
      HasDerivAt Φ (L (E t*Φ t)) t := by
    change HasDerivAt Φ (A*(E t*Φ t)) t
    rw [← Matrix.mul_assoc]
    exact hΦ t ht
  have hI : IntervalIntegrable (fun t ↦ L (E t*Φ t)) volume 0 1 :=
    hIntegrable.const_mul A
  have h := integral_eq_of_hasDerivAt_off_countable_of_le Φ _ zero_le_one hS hC hD hI
  rw [L.intervalIntegral_comp_comm hIntegrable, h₀] at h
  exact crossoverArcBipartiteResponse_det_trace_of_endpoint r s _ _
    (det_crossoverArcBipartiteSolution_eq_one_off_countable r s p q Φ h₀ hS hC hΦ) h

end NHBandPoisson
