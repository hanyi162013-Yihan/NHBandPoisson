module

public import NHBandPoisson.CrossoverCenteredCofactorMeasure
public import NHBandPoisson.CrossoverRankOneMatrixPalmCoarea
public import NHBandPoisson.SchurFlagAmbientRegression
public import NHBandPoisson.RegressionMoments

/-! At the center, the actual rank-one pin regression has independent
Gaussian rows and its mixed velocity determinant is a positive cofactor sum. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "I" => Site (1+k) (l+1)
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
local notation "S" => schurFlagReindexedRingSupport d
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "Y" => SchurFlagSplitRows S q
local notation "J[" i "]" => (Fin 1 ⊕ SchurFlagFreeLabel S q i)

include d q

def crossoverRankOneCenterRowCoefficients (u : U) (i : R) :
    Matrix R (J[i]) ℂ := by
  let C := schurFlagSplitConstraint S q (schurFlagUnitaryColumns u) i
  exact u.valᵀ * schurFlagRowInsertion S q i * (1-Cᴴ*(C*Cᴴ)⁻¹*C)

set_option maxHeartbeats 900000 in
theorem crossoverRankOneCenterRow_eq (u : U) (x : Y) (i j : R) :
    (crossoverRankOneRegressedMatrix d q 0 u x * u.val) i j =
      gaussianRowAction (crossoverRankOneCenterRowCoefficients d q u i j) (x i) := by
  let Q : Matrix R (Fin 1) ℂ := schurFlagUnitaryColumns u
  let E : Matrix R (J[i]) ℂ := schurFlagRowInsertion S q i
  let C : Matrix (Fin 1) (J[i]) ℂ := schurFlagSplitConstraint S q Q i
  let P : Matrix (J[i]) (J[i]) ℂ := 1-Cᴴ*(C*Cᴴ)⁻¹*C
  have hA : schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ (0 : ℂ)) 0 = 0 := by
    ext a b
    have hab : b=a := Subsingleton.elim _ _
    subst b
    simp
  have hRow : crossoverRankOneRegressedMatrix d q 0 u x i = E *ᵥ (P *ᵥ x i) := by
    rw [crossoverRankOneRegressedMatrix,schurFlagSplitRowsMatrix_eq_rowInsertion]
    change E *ᵥ (schurFlagIntrinsicRegressionMap S q (Q,_) x i) = _
    rw [hA]
    congr 1
    simp only [schurFlagIntrinsicRegressionMap]
    have hZero : (Q * (0 : Matrix (Fin 1) (Fin 1) ℂ)) i = (0 : Fin 1 → ℂ) := by
      rw [Matrix.mul_zero]
      rfl
    rw [hZero]
    simp only [gaussianConstraintLift,Matrix.mulVec_zero,add_zero,Matrix.sub_mulVec,
      Matrix.one_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,P,C]
  change ((crossoverRankOneRegressedMatrix d q 0 u x i) ᵥ* u.val) j = _
  rw [hRow]
  have h := Matrix.vecMul_transpose u.valᵀ (E *ᵥ (P *ᵥ x i))
  rw [Matrix.transpose_transpose] at h
  rw [h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rfl

/-- The pinned determinant with a prescribed first column in the unitary
frame. Its other columns are the actual conditional Gaussian matrix. -/
def crossoverRankOneCenterBorder (u : U) (a : R→ℂ) (x : Y) : ℂ := by
  exact ((crossoverRankOneRegressedMatrix d q 0 u x * u.val).updateCol (Sum.inl 0) a).det

private theorem crossoverRankOneCenterBorder_eq (u : U) (a : R→ℂ) (x : Y) :
    crossoverRankOneCenterBorder d q u a x =
      (crossoverBorderedMatrix (Sum.inl 0)
        (fun i x j ↦ gaussianRowAction (crossoverRankOneCenterRowCoefficients d q u i j) x)
        a x).det := by
  unfold crossoverRankOneCenterBorder
  congr 1
  ext i j
  by_cases hj : j = Sum.inl 0
  · simp [crossoverBorderedMatrix,crossoverBorderedRow,hj]
  · simp [crossoverBorderedMatrix,crossoverBorderedRow,hj,
      crossoverRankOneCenterRow_eq]

/-- The omitted-row coefficient for a fixed Haar line at the center. -/
def crossoverRankOneCenterCofactorWeight (σ : ℝ≥0) (u : U) (i : R) : ℝ :=
  ∫ x : Y, ‖crossoverRankOneCenterBorder d q u (Pi.single i 1) x‖^2
    ∂schurFlagRegressionSampleLaw S q σ

theorem crossoverRankOneCenterCofactorWeight_nonneg (σ : ℝ≥0) (u : U) (i : R) :
    0 ≤ crossoverRankOneCenterCofactorWeight d q σ u i :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem integral_crossoverRankOneCenterBorder_mul_conj (σ : ℝ≥0) (u : U) (a b : R→ℂ) :
    (∫ x : Y, crossoverRankOneCenterBorder d q u a x *
      conj (crossoverRankOneCenterBorder d q u b x) ∂schurFlagRegressionSampleLaw S q σ) =
        ∑ i, a i * conj (b i) * (crossoverRankOneCenterCofactorWeight d q σ u i : ℂ) := by
  let μ (i : R) := Measure.pi (fun _ : J[i] ↦ circularGaussian σ)
  let A (i j : R) := crossoverRankOneCenterRowCoefficients d q u i j
  let r (i : R) (x : J[i] → ℂ) (j : R) := gaussianRowAction (A i j) x
  have hμ (i : R) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  let _ : ∀ i, IsProbabilityMeasure (μ i) := hμ
  have hFirst (i j : R) : Integrable (fun x ↦ r i x j) (μ i) :=
    (memLp_two_gaussianRowAction σ (A i j)).integrable (by norm_num)
  have hSecond (i j p : R) : Integrable (fun x ↦ r i x j * conj (r i x p)) (μ i) := by
    simpa only [r,μ,add_zero] using integrable_gaussianRowAffine_mul_conj σ (A i j) (A i p) 0 0
  have hZero (i j : R) : (∫ x, r i x j ∂μ i)=0 := integral_gaussianRowAction σ (A i j)
  simp only [crossoverRankOneCenterCofactorWeight,crossoverRankOneCenterBorder_eq]
  exact integral_crossoverBorderedDet_mul_conj_eq_diagonal μ (Sum.inl 0) r a b hFirst hSecond hZero

theorem integral_crossoverRankOneCenterBlockBorder_mul_conj (σ : ℝ≥0) (u : U)
    (g b : Fin (l+1)→ℂ) :
    let a (f : Fin (l+1)→ℂ) (i : R) := f (d i).1 * u.val i (Sum.inl 0)
    (∫ x : Y, crossoverRankOneCenterBorder d q u (a g) x *
      conj (crossoverRankOneCenterBorder d q u (a b) x) ∂schurFlagRegressionSampleLaw S q σ) =
      ∑ i, g (d i).1 * conj (b (d i).1) *
        ((‖u.val i (Sum.inl 0)‖^2 * crossoverRankOneCenterCofactorWeight d q σ u i : ℝ) : ℂ) := by
  intro a
  rw [integral_crossoverRankOneCenterBorder_mul_conj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [a,map_mul,Complex.ofReal_mul]
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  ring

theorem integrable_sq_norm_crossoverRankOneCenterBorder (σ : ℝ≥0) (u : U) (a : R→ℂ) :
    Integrable (fun x : Y ↦ ‖crossoverRankOneCenterBorder d q u a x‖^2)
      (schurFlagRegressionSampleLaw S q σ) := by
  let μ (i : R) := Measure.pi (fun _ : J[i] ↦ circularGaussian σ)
  let A (i j : R) := crossoverRankOneCenterRowCoefficients d q u i j
  let r (i : R) (x : J[i] → ℂ) (j : R) := gaussianRowAction (A i j) x
  have hμ (i : R) : IsProbabilityMeasure (μ i) := by dsimp [μ]; infer_instance
  let _ : ∀ i, IsProbabilityMeasure (μ i) := hμ
  have hFirst (i j : R) : Integrable (fun x ↦ r i x j) (μ i) :=
    (memLp_two_gaussianRowAction σ (A i j)).integrable (by norm_num)
  have hSecond (i j p : R) : Integrable (fun x ↦ r i x j * conj (r i x p)) (μ i) := by
    simpa only [r,μ,add_zero] using integrable_gaussianRowAffine_mul_conj σ (A i j) (A i p) 0 0
  simp only [crossoverRankOneCenterBorder_eq]
  exact integrable_sq_norm_crossoverBorderedDet μ (Sum.inl 0) r a hFirst hSecond

end NHBandPoisson
