module

public import NHBandPoisson.AmplitudeSiteForm

/-! Weighted covariance and its transformation from site differences to bonds. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {J I K : Type*} [Fintype J]

/-- The vector-valued expectation under real weights. -/
noncomputable def weightedVectorMean (p : J → ℝ) (u : J → I → ℂ) : I → ℂ :=
  fun i ↦ amplitudeMean p (fun j ↦ u j i)

/-- A weighted second moment plus a multiple of its mean's rank-one moment. -/
noncomputable def weightedDifferenceMoment (p : J → ℝ) (u : J → I → ℂ) (t : ℝ) :
    Matrix I I ℂ :=
  (∑ j, p j • Matrix.vecMulVec (u j) (star (u j))) +
    t • Matrix.vecMulVec (weightedVectorMean p u) (star (weightedVectorMean p u))

/-- Translating a vector-valued variable subtracts the same vector from its mean. -/
theorem weightedVectorMean_sub_const (p : J → ℝ) (u : J → I → ℂ) (v : I → ℂ)
    (hp : ∑ j, p j = 1) :
    weightedVectorMean p (fun j ↦ u j - v) = weightedVectorMean p u - v := by
  funext i
  exact amplitudeMean_sub_const p (fun j ↦ u j i) (v i) hp

private theorem weightedCross_sub (p : J → ℝ) (u v : J → ℂ) (a b : ℂ)
    (hp : ∑ j, p j = 1) :
    (∑ j, (p j : ℂ) * ((u j - a) * (v j - b))) -
      amplitudeMean p (fun j ↦ u j - a) * amplitudeMean p (fun j ↦ v j - b) =
    (∑ j, (p j : ℂ) * (u j * v j)) - amplitudeMean p u * amplitudeMean p v := by
  have hpc : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp
  rw [amplitudeMean_sub_const p u a hp, amplitudeMean_sub_const p v b hp]
  have hf (j : J) : (p j : ℂ) * ((u j - a) * (v j - b)) =
      (p j : ℂ) * (u j * v j) - ((p j : ℂ) * u j) * b -
        a * ((p j : ℂ) * v j) + (p j : ℂ) * (a * b) := by ring
  simp only [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hpc, one_mul, amplitudeMean]
  ring

/-- Centering makes the covariance invariant under a common translation. -/
theorem weightedDifferenceMoment_sub_const (p : J → ℝ) (u : J → I → ℂ) (v : I → ℂ)
    (hp : ∑ j, p j = 1) :
    weightedDifferenceMoment p (fun j ↦ u j - v) (-1) = weightedDifferenceMoment p u (-1) := by
  ext i k
  simp only [weightedDifferenceMoment, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.star_apply, Complex.star_def, map_sub,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg]
  have hconj (a : J → ℂ) : conj (amplitudeMean p a) = amplitudeMean p (fun j ↦ conj (a j)) := by
    simp only [amplitudeMean, map_sum, map_mul, Complex.conj_ofReal]
  simp only [weightedVectorMean, Pi.sub_apply, hconj, map_sub]
  exact weightedCross_sub p (fun j ↦ u j i) (fun j ↦ conj (u j k)) (v i) (conj (v k)) hp

theorem weightedDifferenceMoment_eq_centered_add (p : J → ℝ) (u : J → I → ℂ) (t : ℝ) :
    weightedDifferenceMoment p u (t - 1) =
      weightedDifferenceMoment p u (-1) +
        t • Matrix.vecMulVec (weightedVectorMean p u) (star (weightedVectorMean p u)) := by
  unfold weightedDifferenceMoment
  rw [sub_eq_add_neg, add_smul]
  abel

/-- Changing vectors at zero-weight slots leaves the moment unchanged. -/
theorem weightedDifferenceMoment_congr_support (p : J → ℝ) (u v : J → I → ℂ) (t : ℝ)
    (h : ∀ j, p j ≠ 0 → u j = v j) :
    weightedDifferenceMoment p u t = weightedDifferenceMoment p v t := by
  have hmean : weightedVectorMean p u = weightedVectorMean p v := by
    funext i
    unfold weightedVectorMean amplitudeMean
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : p j = 0
    · simp [hj]
    · exact congrArg (fun w : I → ℂ ↦ (p j : ℂ) * w i) (h j hj)
  unfold weightedDifferenceMoment
  rw [hmean]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p j = 0
  · simp [hj]
  · rw [h j hj]

variable [Fintype I]

/-- Pulling back a rank-one Gram moment is the same as applying the linear
map to its vector. -/
theorem mul_vecMulVec_star_mul_conjTranspose (B : Matrix K I ℂ) (u : I → ℂ) :
    B * Matrix.vecMulVec u (star u) * Bᴴ = Matrix.vecMulVec (B *ᵥ u) (star (B *ᵥ u)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Matrix.conjTranspose_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The weighted mean commutes with a common linear map. -/
theorem mulVec_weightedVectorMean (B : Matrix K I ℂ) (p : J → ℝ) (u : J → I → ℂ) :
    B *ᵥ weightedVectorMean p u = weightedVectorMean p (fun j ↦ B *ᵥ u j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, weightedVectorMean, amplitudeMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- A linear map on the increments induces the corresponding congruence on
the weighted moment. -/
theorem mul_weightedDifferenceMoment_mul_conjTranspose
    (B : Matrix K I ℂ) (p : J → ℝ) (u : J → I → ℂ) (t : ℝ) :
    B * weightedDifferenceMoment p u t * Bᴴ =
      weightedDifferenceMoment p (fun j ↦ B *ᵥ u j) t := by
  simp only [weightedDifferenceMoment, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_star_mul_conjTranspose,
    mulVec_weightedVectorMean]

end NHBandPoisson
