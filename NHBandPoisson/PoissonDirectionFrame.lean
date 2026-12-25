module

public import NHBandPoisson.PoissonDirectionMoment
public import NHBandPoisson.RevisedCoreMarkov

/-! The normalization in (6.6) cancels the Frobenius norm. The bound holds
for every isometry, including restrictions to a proper solution subspace. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private theorem direction_trace (A : Matrix I J ℂ) :
    (A * Aᴴ).trace.re = matrixSquareMass A := by
  change Complex.reCLM (∑ i, ∑ j, A i j * star (A i j)) = _
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  unfold matrixSquareMass
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change (A i j*starRingEnd ℂ (A i j)).re = _
  rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem direction_compression [DecidableEq K] (A : Matrix I J ℂ)
    (V : Matrix J K ℂ) (hv : Vᴴ * V = 1) :
    matrixSquareMass (A * V) ≤ matrixSquareMass A := by
  let B := A*V
  let R := A-B*Vᴴ
  have h : R*Rᴴ=A*Aᴴ-B*Bᴴ := by
    unfold R
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    have h₁ : B*Vᴴ*Aᴴ=B*Bᴴ := by rw [Matrix.mul_assoc,show Bᴴ=Vᴴ*Aᴴ from Matrix.conjTranspose_mul _ _]
    have h₂ : B*Vᴴ*(V*Bᴴ)=B*Bᴴ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
    rw [h₁,h₂,← Matrix.mul_assoc A,sub_self,sub_zero]
  have h0 := matrixSquareMass_nonneg R
  rw [← direction_trace,h,Matrix.trace_sub,Complex.sub_re,direction_trace,direction_trace] at h0
  exact sub_nonneg.mp h0

private theorem direction_dot (v : J → ℂ) :
    (star v ⬝ᵥ v).re = directionTotal v := by
  change Complex.reCLM (∑ i, star (v i)*v i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ (v i)*v i).re = _
  rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem directionTotal_frame [DecidableEq K] (V : Matrix J K ℂ)
    (hv : Vᴴ * V = 1) (v : K → ℂ) :
    directionTotal (V *ᵥ v) = directionTotal v := by
  rw [← direction_dot,← direction_dot,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,hv,Matrix.one_mulVec]

variable [DecidableEq J] [DecidableEq K]

theorem direction_frame_eq (W : ℕ) (A : Matrix I J ℂ) (V : Matrix J K ℂ)
    (hv : Vᴴ * V = 1) (v : K → ℂ) :
    revisedCoreDirection W A (WithLp.toLp 2 (V *ᵥ v)) =
      (matrixSquareMass A)⁻¹*((W:ℝ)*directionMatrix (A*V) v) := by
  rw [revisedCoreDirection,revisedCoreHS,div_pow,mul_pow,div_pow,Real.sq_sqrt
    (matrixSquareMass_nonneg _),Real.sq_sqrt (Nat.cast_nonneg W),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change directionTotal (A *ᵥ (V *ᵥ v))/(matrixSquareMass A / W * directionTotal (V *ᵥ v)) = _
  rw [Matrix.mulVec_mulVec,directionTotal_frame _ hv,directionMatrix]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

def directionDensity (W : ℕ) (b : K → ℝ) (d : K → ℂ) (v : K → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (directionTilt W b v * directionLinear d v)

set_option maxHeartbeats 800000 in
theorem direction_frame_integral (A : Matrix I J ℂ) (V : Matrix J K ℂ)
    (hv : Vᴴ * V = 1) {c : ℝ} (hc : 0<c) (hc' : c≤1) (b : K → ℝ)
    (hb : ∀ j,0≤b j) (d : K → ℂ) (hw : W≤Fintype.card K+1) :
    (∫⁻ v, directionDensity W b d v *
      (if directionAverage b v ≤ 1-c then
        ENNReal.ofReal (revisedCoreDirection W A (WithLp.toLp 2 (V *ᵥ v))) else 0)
        ∂directionGaussian K) ≤
      ENNReal.ofReal (3*directionBound c) * ∫⁻ v,directionDensity W b d v ∂directionGaussian K := by
  let M := matrixSquareMass A
  let F (v : K → ℂ) := directionClip W c b v * (directionMatrix (A*V) v * directionLinear d v)
  have hM : 0≤M := matrixSquareMass_nonneg _
  have h (v : K → ℂ) : directionDensity W b d v *
      (if directionAverage b v ≤ 1-c then
        ENNReal.ofReal (revisedCoreDirection W A (WithLp.toLp 2 (V *ᵥ v))) else 0) =
      ENNReal.ofReal M⁻¹ * ENNReal.ofReal (F v) := by
    unfold F directionClip directionDensity
    split
    · rw [direction_frame_eq W A V hv,← ENNReal.ofReal_mul (inv_nonneg.mpr hM),
        ← ENNReal.ofReal_mul (mul_nonneg (show 0≤directionTilt W b v from Real.exp_nonneg _) (directionLinear_nonneg d v))]
      unfold M
      congr 1
      ring
    · simp
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hBound := direction_matrix_moment hc hc' b hb (A*V) d hw
  refine (mul_le_mul_of_nonneg_left hBound (bot_le : (0:ℝ≥0∞)≤ENNReal.ofReal M⁻¹)).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hM)]
  have hC : M⁻¹*matrixSquareMass (A*V) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (direction_compression A V hv) (inv_nonneg.mpr hM)).trans
      (inv_mul_le_one)
  exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr hC)

end NHBandPoisson

