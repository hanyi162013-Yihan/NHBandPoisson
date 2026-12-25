module

public import NHBandPoisson.ExponentialScoreVectorCovariance

/-! Covariances of the linear scores for normalized spherical power sums. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

def centeredExponentialPower (k : ℕ) (x : ℝ) : ℝ := x ^ k - (k.factorial : ℝ)

def exponentialPowerScore (k : ℕ) (x : ℝ) : ℝ :=
  centeredExponentialPower k x - (k : ℝ) * (k.factorial : ℝ) * (x - 1)

theorem continuous_exponentialPowerScore (k : ℕ) : Continuous (exponentialPowerScore k) := by
  unfold exponentialPowerScore centeredExponentialPower
  fun_prop

theorem memLp_unitExp_pow_two (k : ℕ) : MemLp (fun x : ℝ ↦ x ^ k) 2 (expMeasure 1) := by
  apply (memLp_two_iff_integrable_sq (measurable_id.pow_const k).aestronglyMeasurable).2
  simpa only [pow_mul, id_eq] using integrable_unitExp_pow (k * 2)

theorem memLp_centeredExponentialPower_two (k : ℕ) :
    MemLp (centeredExponentialPower k) 2 (expMeasure 1) :=
  (memLp_unitExp_pow_two k).sub (memLp_const _)

theorem memLp_exponentialPowerScore_two (k : ℕ) :
    MemLp (exponentialPowerScore k) 2 (expMeasure 1) :=
  (memLp_centeredExponentialPower_two k).sub ((memLp_unitExp_two.sub (memLp_const 1)).const_mul _)

theorem integral_centeredExponentialPower (k : ℕ) :
    (∫ x, centeredExponentialPower k x ∂expMeasure 1) = 0 := by
  unfold centeredExponentialPower
  rw [integral_sub (integrable_unitExp_pow k) (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_unitExp_pow, sub_self]

theorem centeredExponentialPower_one (x : ℝ) : centeredExponentialPower 1 x = x - 1 := by
  norm_num [centeredExponentialPower]

theorem integral_exponentialPowerScore (k : ℕ) :
    (∫ x, exponentialPowerScore k x ∂expMeasure 1) = 0 := by
  have hC (j : ℕ) := (memLp_centeredExponentialPower_two j).integrable (by norm_num)
  simp only [exponentialPowerScore, ← centeredExponentialPower_one]
  rw [integral_sub (hC k) ((hC 1).const_mul _), integral_const_mul,
    integral_centeredExponentialPower, integral_centeredExponentialPower, mul_zero, sub_zero]

theorem integral_centeredExponentialPower_mul (k l : ℕ) :
    (∫ x, centeredExponentialPower k x * centeredExponentialPower l x ∂expMeasure 1) =
      ((k + l).factorial : ℝ) - (k.factorial : ℝ) * (l.factorial : ℝ) := by
  have hEq (x : ℝ) : centeredExponentialPower k x * centeredExponentialPower l x =
      (x ^ (k + l) - (l.factorial : ℝ) * x ^ k - (k.factorial : ℝ) * x ^ l) +
        (k.factorial : ℝ) * (l.factorial : ℝ) := by
    rw [centeredExponentialPower, centeredExponentialPower, pow_add]
    ring
  simp_rw [hEq]
  have hK := (integrable_unitExp_pow k).const_mul (l.factorial : ℝ)
  have hL := (integrable_unitExp_pow l).const_mul (k.factorial : ℝ)
  have hAdd := integral_add (((integrable_unitExp_pow (k + l)).sub hK).sub hL)
    (integrable_const ((k.factorial : ℝ) * l.factorial))
  have hSub := integral_sub ((integrable_unitExp_pow (k + l)).sub hK) hL
  simp only [Pi.sub_apply] at hAdd hSub
  rw [hAdd, hSub, integral_sub (integrable_unitExp_pow (k + l)) hK, integral_const_mul, integral_const_mul,
    integral_unitExp_pow, integral_unitExp_pow, integral_unitExp_pow, integral_const, probReal_univ, one_smul]
  ring

theorem integral_centeredExponentialPower_mul_one (k : ℕ) :
    (∫ x, centeredExponentialPower k x * centeredExponentialPower 1 x ∂expMeasure 1) =
      (k : ℝ) * (k.factorial : ℝ) := by
  rw [integral_centeredExponentialPower_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  norm_num
  ring

theorem integral_exponentialPowerScore_mul (k l : ℕ) :
    (∫ x, exponentialPowerScore k x * exponentialPowerScore l x ∂expMeasure 1) =
      ((k + l).factorial : ℝ) -
        (1 + (k : ℝ) * l) * (k.factorial : ℝ) * (l.factorial : ℝ) := by
  let K := (k : ℝ) * (k.factorial : ℝ)
  let L := (l : ℝ) * (l.factorial : ℝ)
  let F a b (x : ℝ) := centeredExponentialPower a x * centeredExponentialPower b x
  have hF (a b : ℕ) : Integrable (F a b) (expMeasure 1) :=
    (memLp_centeredExponentialPower_two a).integrable_mul (memLp_centeredExponentialPower_two b)
  have hEq (x : ℝ) : exponentialPowerScore k x * exponentialPowerScore l x =
      F k l x - L * F k 1 x - K * F l 1 x + (K * L) * F 1 1 x := by
    simp only [exponentialPowerScore, ← centeredExponentialPower_one, F]
    dsimp [K, L]
    ring
  simp_rw [hEq]
  have hAdd := integral_add (((hF k l).sub ((hF k 1).const_mul L)).sub ((hF l 1).const_mul K))
    ((hF 1 1).const_mul (K * L))
  have hSub := integral_sub ((hF k l).sub ((hF k 1).const_mul L)) ((hF l 1).const_mul K)
  simp only [Pi.sub_apply] at hAdd hSub
  rw [hAdd, hSub, integral_sub (hF k l) ((hF k 1).const_mul L), integral_const_mul, integral_const_mul,
    integral_const_mul]
  dsimp [F, K, L]
  rw [integral_centeredExponentialPower_mul k l, integral_centeredExponentialPower_mul_one k,
    integral_centeredExponentialPower_mul_one l, integral_centeredExponentialPower_mul_one 1]
  norm_num
  ring

def sphericalPowerMomentCovariance {I : Type*} (p : I → ℕ) : Matrix I I ℝ :=
  fun i j ↦ (((p i + p j).factorial : ℕ) : ℝ) -
    (1 + (p i : ℝ) * (p j : ℝ)) * ((p i).factorial : ℝ) * ((p j).factorial : ℝ)

def exponentialPowerScoreProjection {I : Type*} [Fintype I] (p : I → ℕ) (v : I → ℝ) (x : ℝ) : ℝ :=
  ∑ i, v i * exponentialPowerScore (p i) x

theorem exponentialScoreCovariance_power {I : Type*} (p : I → ℕ) :
    exponentialScoreCovariance (fun i ↦ exponentialPowerScore (p i)) = sphericalPowerMomentCovariance p := by
  ext i j
  exact integral_exponentialPowerScore_mul (p i) (p j)

theorem continuous_exponentialPowerScoreProjection {I : Type*} [Fintype I]
    (p : I → ℕ) (v : I → ℝ) : Continuous (exponentialPowerScoreProjection p v) :=
  continuous_exponentialScoreProjection (fun i ↦ continuous_exponentialPowerScore (p i)) v

theorem memLp_exponentialPowerScoreProjection_two {I : Type*} [Fintype I]
    (p : I → ℕ) (v : I → ℝ) : MemLp (exponentialPowerScoreProjection p v) 2 (expMeasure 1) :=
  memLp_exponentialScoreProjection_two (fun i ↦ memLp_exponentialPowerScore_two (p i)) v

theorem integral_exponentialPowerScoreProjection {I : Type*} [Fintype I]
    (p : I → ℕ) (v : I → ℝ) :
    (∫ x, exponentialPowerScoreProjection p v x ∂expMeasure 1) = 0 :=
  integral_exponentialScoreProjection (fun i ↦ memLp_exponentialPowerScore_two (p i))
    (fun i ↦ integral_exponentialPowerScore (p i)) v

theorem integral_exponentialPowerScoreProjection_sq {I : Type*} [Fintype I]
    (p : I → ℕ) (v : I → ℝ) :
    (∫ x, exponentialPowerScoreProjection p v x ^ 2 ∂expMeasure 1) =
      v ⬝ᵥ sphericalPowerMomentCovariance p *ᵥ v := by
  rw [← exponentialScoreCovariance_power]
  exact integral_exponentialScoreProjection_sq (fun i ↦ memLp_exponentialPowerScore_two (p i)) v

theorem posSemidef_sphericalPowerMomentCovariance {I : Type*} [Fintype I] (p : I → ℕ) :
    (sphericalPowerMomentCovariance p).PosSemidef := by
  rw [← exponentialScoreCovariance_power]
  exact posSemidef_exponentialScoreCovariance (fun i ↦ memLp_exponentialPowerScore_two (p i))

end NHBandPoisson
