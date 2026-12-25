module

public import NHBandPoisson.CrossoverArcBipartiteMeshReadout
public import NHBandPoisson.CrossoverArcCausalGridBorder
public import NHBandPoisson.CrossoverArcEulerPerturbation

/-! The finite causal determinant converges when the mesh size and
the sampled coefficients both vary. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

private theorem crossoverArcBipartiteCoupling_mul (r s p q : ℂ) :
    crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p,q]=
      crossoverArcBipartiteCoupling (r*q) (s*p) :=
  (crossoverArcBipartiteCoefficient_eq_mul r s (fun _ ↦ p) (fun _ ↦ q) 0).symm

theorem tendsto_crossoverArcBipartiteMovingMeshBorder
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    (r s : ℂ) (hrs : r*s≠0) (p q : ℝ→ℂ) (P Q : ℕ→ℕ→ℂ)
    (hp : ∀ t,IntervalIntegrable p volume 0 t) (hq : ∀ t,IntervalIntegrable q volume 0 t)
    (hpm : Measurable p) (hqm : Measurable q) {S : Set ℝ} (hS : S.Countable)
    (hPc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt p t)
    (hQc : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt q t)
    {R : ℝ} (hR₀ : 0≤R)
    (hR : ∀ t∈Icc 0 1,‖crossoverArcBipartiteCoefficient r s p q t‖≤R)
    (hB : ∀ n j,j<N n+1 → ‖crossoverArcBipartiteCoupling (r*Q n j) (s*P n j)‖≤R)
    (e : ℕ→ℝ) (he₀ : ∀ n,0≤e n) (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ n j,j<N n+1 → ‖crossoverArcBipartiteCoupling (r*Q n j) (s*P n j)-
      crossoverArcBipartiteCoefficient r s p q (crossoverArcMeshTime (N n) j)‖≤e n) :
    Tendsto (fun n ↦ (crossoverArcEulerCausalBorder r s ((1/(N n+1):ℝ):ℂ)
      (P n) (Q n) (N n+1)).det) atTop (𝓝 (crossoverArcBipartiteResponse r s p q)) := by
  let δ (n : ℕ) : ℂ := ((1/(N n+1):ℝ):ℂ)
  let t (n : ℕ) := crossoverArcMeshTime (N n)
  let U (n : ℕ) := crossoverArcEulerTransfer r s (δ n) (P n) (Q n)
  let V (n : ℕ) := crossoverArcEulerTransfer r s (δ n) (p ∘ t n) (q ∘ t n)
  let L (n j : ℕ) : M := δ n • crossoverArcBipartiteCoupling (r*Q n j) (s*P n j)
  let K (n j : ℕ) : M := δ n • crossoverArcBipartiteCoefficient r s p q (t n j)
  let Φ := crossoverArcBipartiteTransfer r s p q
  have hδ (n : ℕ) : ‖δ n‖=(1/(N n+1):ℝ) := by
    dsimp only [δ]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hV : Tendsto (fun n ↦ V n (N n+1)) atTop (𝓝 (Φ 1)) :=
    (tendsto_crossoverArcBipartiteEulerTransfer r s p q hp hq hpm hqm hS hPc hQc hR).comp hN
  have hLT (n j : ℕ) (hj : j<N n+1) : ‖L n j‖≤(1/(N n+1):ℝ)*R := by
    dsimp only [L]
    rw [norm_smul,hδ n]
    exact mul_le_mul_of_nonneg_left (hB n j hj) (by positivity)
  have hKT (n j : ℕ) (hj : j<N n+1) : ‖K n j‖≤(1/(N n+1):ℝ)*R := by
    dsimp only [K]
    rw [norm_smul,hδ n]
    exact mul_le_mul_of_nonneg_left (hR _ (crossoverArcMeshTime_mem (N n) hj.le)) (by positivity)
  have hStepU (n j : ℕ) (_ : j<N n+1) : U n (j+1)=(1+L n j)*U n j := by
    dsimp only [U,L]
    rw [crossoverArcEulerTransfer,crossoverArcBipartiteCoupling_mul]
  have hStepV (n j : ℕ) (_ : j<N n+1) : V n (j+1)=(1+K n j)*V n j := by
    dsimp only [V,K]
    rw [crossoverArcEulerTransfer,crossoverArcBipartiteCoefficient_eq_mul]
    rfl
  have hLK (n j : ℕ) (hj : j<N n+1) : ‖L n j-K n j‖≤(1/(N n+1):ℝ)*e n := by
    dsimp only [L,K]
    rw [← smul_sub,norm_smul,hδ n]
    exact mul_le_mul_of_nonneg_left (hE n j hj) (by positivity)
  have hU := tendsto_crossoverArcEuler_of_uniform_factor_error_on_meshes N U V L K e hR₀
    he he₀ (fun _ ↦ rfl) (fun _ ↦ rfl) hLT hKT hStepU hStepV hLK hV
  have hTr : Continuous (Matrix.trace : M→ℂ) := by
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hDet : Continuous (Matrix.det : M→ℂ) := continuous_id.matrix_det
  obtain ⟨hAtZero,hC,hDeriv⟩ := crossoverArcBipartiteTransfer_regular r s p q hp hq hpm hqm hPc hQc hR
  have hTerminal : (Φ 1).det=1 :=
    det_crossoverArcBipartiteSolution_eq_one_off_countable r s p q Φ hAtZero hS hC hDeriv
  have hResponse : r*s*crossoverArcBipartiteResponse r s p q=(Φ 1).trace-(Φ 1).det-1 := by
    rw [hTerminal,mul_crossoverArcBipartiteResponse_eq_trace r s p q hp hq hpm hqm hS hPc hQc hR]
    ring
  have hBalance (n : ℕ) :
      r*s*(crossoverArcEulerCausalBorder r s (δ n) (P n) (Q n) (N n+1)).det=
        (U n (N n+1)).trace-(U n (N n+1)).det-1 := by
    rw [det_crossoverArcEulerCausalBorder,crossoverArcEulerReadout_det_trace_balance]
  have h := ((hTr.continuousAt.tendsto.comp hU).sub (hDet.continuousAt.tendsto.comp hU)).sub_const (1:ℂ)
  change Tendsto (fun n ↦ (U n (N n+1)).trace-(U n (N n+1)).det-1) atTop
    (𝓝 ((Φ 1).trace-(Φ 1).det-1)) at h
  simp_rw [← hBalance,← hResponse] at h
  simpa only [← mul_assoc,inv_mul_cancel₀ hrs,one_mul] using h.const_mul (r*s)⁻¹

end NHBandPoisson
