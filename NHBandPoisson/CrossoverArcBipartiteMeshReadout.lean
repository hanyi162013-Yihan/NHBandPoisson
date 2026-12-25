module

public import NHBandPoisson.CrossoverArcBipartiteMeshLimit
public import NHBandPoisson.CrossoverArcEulerDeterminantLimit

/-! The discrete determinant balance recovers the continuum
response from the convergent transfer endpoint. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem tendsto_crossoverArcBipartiteEulerReadout_det (r s : ℂ) (hrs : r*s≠0) (p q : ℝ→ℂ)
    (hp : ∀ t,IntervalIntegrable p volume 0 t) (hq : ∀ t,IntervalIntegrable q volume 0 t)
    (hpm : Measurable p) (hqm : Measurable q) {S : Set ℝ} (hS : S.Countable)
    (hPc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt p t)
    (hQc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt q t)
    {R B : ℝ} (hB : 0≤B) (hPb : ∀ t∈Icc (0:ℝ) 1,‖p t‖≤B) (hQb : ∀ t∈Icc (0:ℝ) 1,‖q t‖≤B)
    (hR : ∀ t∈Icc (0:ℝ) 1,‖crossoverArcBipartiteCoefficient r s p q t‖≤R) :
    Tendsto (fun n : ℕ ↦ (crossoverArcEulerReadout r s ((1/(n+1):ℝ):ℂ)
      (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)).det)
      atTop (𝓝 (crossoverArcBipartiteResponse r s p q)) := by
  let δ (n : ℕ) : ℂ := ((1/(n+1):ℝ):ℂ)
  let P (n : ℕ) := p ∘ crossoverArcMeshTime n
  let Q (n : ℕ) := q ∘ crossoverArcMeshTime n
  let Y (n : ℕ) := crossoverArcEulerTransfer r s (δ n) (P n) (Q n) (n+1)
  let F (n : ℕ) := (crossoverArcEulerReadout r s (δ n) (P n) (Q n) (n+1)).det
  let Φ := crossoverArcBipartiteTransfer r s p q 1
  let B₀ := crossoverArcBipartiteResponse r s p q
  have hY : Tendsto Y atTop (𝓝 Φ) :=
    tendsto_crossoverArcBipartiteEulerTransfer r s p q hp hq hpm hqm hS hPc hQc hR
  have hTrace : Continuous (Matrix.trace : M→ℂ) := by
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hDet : Tendsto (fun n ↦ (Y n).det) atTop (𝓝 1) :=
    tendsto_crossoverArcEulerTransfer_det r s P Q hB
      (fun n j hj ↦ hPb _ (crossoverArcMeshTime_mem n hj.le))
      (fun n j hj ↦ hQb _ (crossoverArcMeshTime_mem n hj.le))
  have hBalance (n : ℕ) : r*s*F n=(Y n).trace-(Y n).det-1 :=
    crossoverArcEulerReadout_det_trace_balance r s (δ n) (P n) (Q n) (n+1)
  have hContinuum : r*s*B₀=Φ.trace-1-1 := by
    dsimp only [B₀,Φ]
    rw [mul_crossoverArcBipartiteResponse_eq_trace r s p q hp hq hpm hqm hS hPc hQc hR]
    ring
  have h := ((hTrace.continuousAt.tendsto.comp hY).sub hDet).sub_const (1:ℂ)
  change Tendsto (fun n ↦ (Y n).trace-(Y n).det-1) atTop (𝓝 (Φ.trace-1-1)) at h
  simp_rw [← hBalance,← hContinuum] at h
  have h' := h.const_mul (r*s)⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hrs,one_mul] using h'

end NHBandPoisson
