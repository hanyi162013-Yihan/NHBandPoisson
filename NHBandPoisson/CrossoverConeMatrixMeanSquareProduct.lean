module

public import NHBandPoisson.CrossoverConeIncrementMeanSquare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

/-! Frobenius mean-square product comparison for coupled matrix increments. -/

public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

private def crossoverConeFrobeniusLinearEquiv (k : ℕ) : M[k] ≃ₗ[ℝ] E[k] where
  toFun A := WithLp.toLp 2 fun ij ↦ A ij.1 ij.2
  invFun v := Matrix.of fun i j ↦ v (i,j)
  left_inv A := rfl
  right_inv v := by
    ext ij
    rfl
  map_add' A B := rfl
  map_smul' r A := rfl

private theorem norm_crossoverConeFrobeniusLinearEquiv {k : ℕ} (A : M[k]) :
    ‖crossoverConeFrobeniusLinearEquiv k A‖ = ‖A‖ := by
  rw [PiLp.norm_eq_of_L2,frobenius_norm_def,Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  congr 1
  rw [← Finset.univ_product_univ,Finset.sum_product]
  rfl

/-- Matrices in Euclidean coordinates with the Frobenius norm. -/
def crossoverConeFrobeniusCoordinates (k : ℕ) : M[k] ≃ₗᵢ[ℝ] E[k] where
  toLinearEquiv := crossoverConeFrobeniusLinearEquiv k
  norm_map' := norm_crossoverConeFrobeniusLinearEquiv

theorem crossoverConeFrobeniusCoordinates_apply_apply {k : ℕ} (A : M[k]) (i j : Fin k) :
    crossoverConeFrobeniusCoordinates k A (i,j) = A i j := by
  unfold crossoverConeFrobeniusCoordinates crossoverConeFrobeniusLinearEquiv
  rfl

theorem measurable_norm_crossoverConeFrobenius (k : ℕ) : Measurable (fun A : M[k] ↦ ‖A‖) := by
  simp_rw [frobenius_norm_def]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (measurable_id.eval_matrix (i := i) (j := j)).norm.pow_const _).pow_const _

private def crossoverConeFrobeniusLeftMultiply {k : ℕ} (A : M[k]) :
    E[k] →L[ℝ] E[k] :=
  ((crossoverConeFrobeniusCoordinates k : M[k] →ₗ[ℝ] E[k]).comp
    ((LinearMap.mulLeft ℝ A).comp
      ((crossoverConeFrobeniusCoordinates k).symm : E[k] →ₗ[ℝ] M[k]))).mkContinuous
    ‖A‖ (fun v ↦ by
      change ‖crossoverConeFrobeniusCoordinates k
        (A * (crossoverConeFrobeniusCoordinates k).symm v)‖ ≤ ‖A‖ * ‖v‖
      simpa only [LinearIsometryEquiv.norm_map] using
        frobenius_norm_mul A ((crossoverConeFrobeniusCoordinates k).symm v))

private theorem crossoverConeFrobeniusLeftMultiply_apply {k : ℕ} (A B : M[k]) :
    crossoverConeFrobeniusLeftMultiply A (crossoverConeFrobeniusCoordinates k B) =
      crossoverConeFrobeniusCoordinates k (A * B) := by
  change crossoverConeFrobeniusCoordinates k
    (A * ((crossoverConeFrobeniusCoordinates k).symm
      (crossoverConeFrobeniusCoordinates k B))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem norm_crossoverConeFrobeniusLeftMultiply_le {k : ℕ} (A : M[k]) :
    ‖crossoverConeFrobeniusLeftMultiply A‖ ≤ ‖A‖ := by
  apply LinearMap.mkContinuous_norm_le _ (norm_nonneg _)

local instance (k : ℕ) : InnerProductSpace ℝ E[k] := InnerProductSpace.complexToReal

theorem integral_crossoverConeMatrixIncrement_error_sq_le {k : ℕ}
    (ν : ProbabilityMeasure Z[k]) (A B : M[k]) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hX : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-1)) 2 (ν : Measure Z[k]))
    (hY : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-q.2)) 2 (ν : Measure Z[k]))
    (hXM : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-1) ∂(ν : Measure Z[k])‖ ≤ c)
    (hYM : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-q.2) ∂(ν : Measure Z[k])‖ ≤ δ)
    (hXS : (∫ q : Z[k], ‖q.1-1‖^2 ∂(ν : Measure Z[k])) ≤ c)
    (hYS : (∫ q : Z[k], ‖q.1-q.2‖^2 ∂(ν : Measure Z[k])) ≤ δ) :
    (∫ q : Z[k], ‖A*q.1-B*q.2‖^2 ∂(ν : Measure Z[k])) ≤
      (1+4*c+δ)*‖A-B‖^2+3*δ*‖B‖^2 := by
  let F := crossoverConeFrobeniusCoordinates k
  let X (q : Z[k]) := F (q.1-1)
  let Y (q : Z[k]) := F (q.1-q.2)
  have hXS' : (∫ q, ‖X q‖^2 ∂(ν : Measure Z[k])) ≤ c := by simpa only [X,F,LinearIsometryEquiv.norm_map] using hXS
  have hYS' : (∫ q, ‖Y q‖^2 ∂(ν : Measure Z[k])) ≤ δ := by simpa only [Y,F,LinearIsometryEquiv.norm_map] using hYS
  have hU : ‖crossoverConeFrobeniusLeftMultiply (A-B)‖ ≤ ‖F (A-B)‖ := by
    simpa only [F,LinearIsometryEquiv.norm_map] using norm_crossoverConeFrobeniusLeftMultiply_le (A-B)
  have hOne := integral_norm_paired_linear_increment_add_sq_le (ν : Measure Z[k])
    (F (A-B)) (crossoverConeFrobeniusLeftMultiply (A-B)) (crossoverConeFrobeniusLeftMultiply B)
    X Y hX hY (norm_nonneg B) hc hδ hU (norm_crossoverConeFrobeniusLeftMultiply_le B)
    hXM hYM hXS' hYS'
  have hPoint (q : Z[k]) :
      F (A-B) + (crossoverConeFrobeniusLeftMultiply (A-B) (X q) +
        crossoverConeFrobeniusLeftMultiply B (Y q)) = F (A*q.1-B*q.2) := by
    dsimp [X,Y,F]
    simp only [crossoverConeFrobeniusLeftMultiply_apply, ← map_add]
    congr 1
    noncomm_ring
  simp only [hPoint,F,LinearIsometryEquiv.norm_map] at hOne
  exact hOne

set_option maxHeartbeats 2000000 in
theorem lintegral_crossoverConeCoupledFactorProductLaw_frobenius_error_le {k : ℕ}
    (ν : ProbabilityMeasure Z[k]) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hX : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-1)) 2 (ν : Measure Z[k]))
    (hZ : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.2-1)) 2 (ν : Measure Z[k]))
    (hY : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-q.2)) 2 (ν : Measure Z[k]))
    (hXM : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-1) ∂(ν : Measure Z[k])‖ ≤ c)
    (hZM : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.2-1) ∂(ν : Measure Z[k])‖ ≤ c)
    (hYM : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-q.2) ∂(ν : Measure Z[k])‖ ≤ δ)
    (hXS : (∫ q : Z[k], ‖q.1-1‖^2 ∂(ν : Measure Z[k])) ≤ c)
    (hZS : (∫ q : Z[k], ‖q.2-1‖^2 ∂(ν : Measure Z[k])) ≤ c)
    (hYS : (∫ q : Z[k], ‖q.1-q.2‖^2 ∂(ν : Measure Z[k])) ≤ δ) (n : ℕ) :
    (∫⁻ p : Z[k], ENNReal.ofReal ‖p.1-p.2‖^2 ∂(crossoverConeCoupledFactorProductLaw ν n : Measure Z[k])) ≤
      ENNReal.ofReal (1+4*c+δ)^n * ((n:ℝ≥0∞) * ENNReal.ofReal (3*δ) * ENNReal.ofReal ‖(1:M[k])‖^2) := by
  let F := crossoverConeFrobeniusCoordinates k
  let e (p : Z[k]) := ENNReal.ofReal ‖p.1-p.2‖^2
  let b (p : Z[k]) := ENNReal.ofReal ‖p.2‖^2
  have hSub : Measurable (fun p : Z[k] ↦ p.1-p.2) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_fst.eval_matrix.sub measurable_snd.eval_matrix
  have he : Measurable e :=
    ((measurable_norm_crossoverConeFrobenius k).comp hSub).ennreal_ofReal.pow_const 2
  have hb : Measurable b :=
    ((measurable_norm_crossoverConeFrobenius k).comp measurable_snd).ennreal_ofReal.pow_const 2
  have hL : 1 ≤ 1+4*c+δ := by linarith
  have h3δ : 0 ≤ 3*δ := by positivity
  have hB (p : Z[k]) :
      (∫⁻ q, b (p*q) ∂(ν : Measure Z[k])) ≤ ENNReal.ofReal (1+4*c+δ)*b p := by
    let U := crossoverConeFrobeniusLeftMultiply p.2
    let Z (q : Z[k]) := F (q.2-1)
    have hS : (∫ q, ‖Z q‖^2 ∂(ν : Measure Z[k])) ≤ c := by simpa only [Z,F,LinearIsometryEquiv.norm_map] using hZS
    have hU : ‖U‖ ≤ ‖F p.2‖ := by simpa only [U,F,LinearIsometryEquiv.norm_map] using norm_crossoverConeFrobeniusLeftMultiply_le p.2
    have hh := integral_norm_paired_linear_increment_add_sq_le (ν : Measure Z[k])
      (F p.2) U 0 Z (fun _ ↦ (0:E[k])) hZ (memLp_const 0)
      (b := 0) (c := c) (δ := 0) le_rfl hc le_rfl hU (by simp) hZM
      (by simp) hS (by simp)
    have hEq (q : Z[k]) : F p.2 + U (Z q) = F (p.2*q.2) := by
      dsimp [U,Z,F]
      simp only [crossoverConeFrobeniusLeftMultiply_apply, ← map_add,mul_sub,mul_one,add_sub_cancel]
    have hInt : Integrable (fun q : Z[k] ↦ ‖p.2*q.2‖^2) (ν : Measure Z[k]) := by
      have h := ((memLp_const (F p.2)).add (hZ.continuousLinearMap_comp U)).integrable_norm_pow
        (by decide : (2:ℕ) ≠ 0)
      change Integrable (fun q : Z[k] ↦ ‖F p.2 + U (Z q)‖^2) (ν : Measure Z[k]) at h
      simpa only [hEq,F,LinearIsometryEquiv.norm_map] using h
    have hh' : (∫ q : Z[k], ‖p.2*q.2‖^2 ∂(ν : Measure Z[k])) ≤ (1+4*c)*‖p.2‖^2 := by
      simpa only [_root_.zero_apply,add_zero,mul_zero,zero_mul,hEq,F,LinearIsometryEquiv.norm_map] using hh
    change (∫⁻ q : Z[k], (ENNReal.ofReal ‖p.2*q.2‖)^2 ∂(ν : Measure Z[k])) ≤
      ENNReal.ofReal (1+4*c+δ)*(ENNReal.ofReal ‖p.2‖)^2
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ ↦ sq_nonneg _)),
      ← ENNReal.ofReal_mul (le_trans zero_le_one hL)]
    exact ENNReal.ofReal_le_ofReal (hh'.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have hE (p : Z[k]) :
      (∫⁻ q, e (p*q) ∂(ν : Measure Z[k])) ≤ ENNReal.ofReal (1+4*c+δ)*e p+ENNReal.ofReal (3*δ)*b p := by
    let U := crossoverConeFrobeniusLeftMultiply (p.1-p.2)
    let V := crossoverConeFrobeniusLeftMultiply p.2
    let X (q : Z[k]) := F (q.1-1)
    let Y (q : Z[k]) := F (q.1-q.2)
    have hEq (q : Z[k]) : F (p.1-p.2) + (U (X q)+V (Y q)) = F (p.1*q.1-p.2*q.2) := by
      dsimp [U,V,X,Y,F]
      simp only [crossoverConeFrobeniusLeftMultiply_apply, ← map_add]
      congr 1
      noncomm_ring
    have hInt : Integrable (fun q : Z[k] ↦ ‖p.1*q.1-p.2*q.2‖^2) (ν : Measure Z[k]) := by
      have h := ((memLp_const (F (p.1-p.2))).add
        ((hX.continuousLinearMap_comp U).add (hY.continuousLinearMap_comp V))).integrable_norm_pow
          (by decide : (2:ℕ) ≠ 0)
      change Integrable (fun q : Z[k] ↦ ‖F (p.1-p.2) + (U (X q)+V (Y q))‖^2) (ν : Measure Z[k]) at h
      simpa only [hEq,F,LinearIsometryEquiv.norm_map] using h
    have hh := integral_crossoverConeMatrixIncrement_error_sq_le ν p.1 p.2 hc hδ hX hY hXM hYM hXS hYS
    change (∫⁻ q : Z[k], (ENNReal.ofReal ‖p.1*q.1-p.2*q.2‖)^2 ∂(ν : Measure Z[k])) ≤
      ENNReal.ofReal (1+4*c+δ)*(ENNReal.ofReal ‖p.1-p.2‖)^2+ENNReal.ofReal (3*δ)*(ENNReal.ofReal ‖p.2‖)^2
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ ↦ sq_nonneg _)),
      ← ENNReal.ofReal_mul (le_trans zero_le_one hL), ← ENNReal.ofReal_mul h3δ,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hh
  have hPow := lintegral_crossoverConeCoupledFactorProductLaw_error_le ν e b he hb
    (ENNReal.ofReal (1+4*c+δ)) (ENNReal.ofReal (3*δ)) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hL) hE hB n
  simpa only [e,b,Prod.fst_one,Prod.snd_one,sub_self,norm_zero,ENNReal.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using hPow

end NHBandPoisson
