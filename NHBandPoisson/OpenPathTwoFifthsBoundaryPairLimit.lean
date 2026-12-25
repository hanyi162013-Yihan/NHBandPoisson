module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryCovariance
public import NHBandPoisson.OpenPathFlatLinearTiltedDensity
public import NHBandPoisson.MultivariateGaussianCoordinateLimit

/-! The first and last Gaussian increments become independent.
An antisymmetric boundary tilt leaves a finite opposite mean at each end. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathBoundaryIndex (n : ℕ) (j : Fin 2) : Fin (n + 1) :=
  if j = 0 then 0 else Fin.last n

def openPathBoundaryPair {n : ℕ} (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j ↦ x (openPathBoundaryIndex n j))

theorem continuous_openPathBoundaryPair (n : ℕ) :
    Continuous (openPathBoundaryPair (n := n)) := by
  unfold openPathBoundaryPair
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ continuous_apply _)

def openPathBoundaryDifference (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single 0 1 - Pi.single (Fin.last n) 1

def openPathTwoFifthsBoundaryPairMean (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j ↦ if j = 0 then a * openPathTwoFifthsBoundaryVariance else -a * openPathTwoFifthsBoundaryVariance)

def openPathTwoFifthsBoundaryPairCovariance : Matrix (Fin 2) (Fin 2) ℝ :=
  openPathTwoFifthsBoundaryVariance • 1

theorem openPathFlatLinearTiltedIncrementLaw_map_boundaryPair {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v).map openPathBoundaryPair =
      multivariateGaussianProbabilityLaw
        (gaussianCoordinateMap (openPathBoundaryIndex n) (openPathFlatLinearTiltShift q v))
        (((openPathFlatPrecision q n)⁻¹).submatrix (openPathBoundaryIndex n) (openPathBoundaryIndex n)) := by
  let A := (openPathFlatPrecision q n)⁻¹
  let u := openPathFlatLinearTiltShift q v
  let e := openPathBoundaryIndex n
  let f (x : EuclideanSpace ℝ (Fin (n + 1))) := (x + u).ofLp
  have hA := (posDef_openPathFlatPrecision hq hq' n).inv.posSemidef
  have hf : Measurable f := by unfold f; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, openPathFlatLinearTiltedIncrementLaw_eq_map_add hq hq' v,
    Measure.map_map (continuous_openPathBoundaryPair n).measurable hf]
  unfold openPathFlatQuadraticIncrementLaw
  rw [inv_one, one_smul]
  change (multivariateGaussian 0 A).map (openPathBoundaryPair ∘ f) =
    multivariateGaussian (gaussianCoordinateMap e u) (A.submatrix e e)
  have he : openPathBoundaryPair ∘ f = (gaussianCoordinateMap e) ∘ (fun x ↦ x + u) := rfl
  rw [he, ← Measure.map_map (gaussianCoordinateMap e).continuous.measurable (by fun_prop),
    multivariateGaussian_zero_map_add_right, multivariateGaussian_map_gaussianCoordinateMap u hA e]

theorem tendsto_openPathTwoFifthsBoundaryCovariance_of_length
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (i j : Fin 2) :
    Tendsto (fun n ↦ (((openPathFlatPrecision (2 / 5) (m n))⁻¹).submatrix
        (openPathBoundaryIndex (m n)) (openPathBoundaryIndex (m n))) i j) atTop
      (𝓝 (openPathTwoFifthsBoundaryPairCovariance i j)) := by
  let N (n : ℕ) := m n - 1
  have hN : Tendsto N atTop atTop := tendsto_atTop.mpr fun k ↦ by
    filter_upwards [hm.eventually_ge_atTop (k + 1)] with n hn
    change k ≤ m n - 1
    omega
  have hDiag := tendsto_openPathFlatPrecision_inv_twoFifths_boundary_covariance.1
  have hOff := tendsto_openPathFlatPrecision_inv_twoFifths_boundary_covariance.2
  have hDiag' := hDiag.congr fun n ↦ (openPathFlatPrecision_inv_twoFifths_boundary_diag_eq n).symm
  have hOff' := hOff.congr fun n ↦ (openPathFlatPrecision_inv_twoFifths_boundary_offDiag_eq n).symm
  have hSize : ∀ᶠ n in atTop, N n + 1 = m n := by
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    unfold N
    omega
  fin_cases i <;> fin_cases j
  · simp only [openPathTwoFifthsBoundaryPairCovariance, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    refine (hDiag.comp hN).congr' ?_
    filter_upwards [hSize] with n hn
    change (openPathFlatPrecision (2 / 5) (N n + 1))⁻¹ 0 0 = _
    rw [hn]
    rfl
  · have hZero : openPathTwoFifthsBoundaryPairCovariance 0 1 = 0 := by simp [openPathTwoFifthsBoundaryPairCovariance]
    change Tendsto _ atTop (𝓝 (openPathTwoFifthsBoundaryPairCovariance 0 1))
    rw [hZero]
    refine (hOff'.comp hN).congr' ?_
    filter_upwards [hSize] with n hn
    change (openPathFlatPrecision (2 / 5) (N n + 1))⁻¹ 0 (Fin.last (N n + 1)) = _
    rw [hn]
    rfl
  · have hZero : openPathTwoFifthsBoundaryPairCovariance 1 0 = 0 := by simp [openPathTwoFifthsBoundaryPairCovariance]
    change Tendsto _ atTop (𝓝 (openPathTwoFifthsBoundaryPairCovariance 1 0))
    rw [hZero]
    refine (hOff.comp hN).congr' ?_
    filter_upwards [hSize] with n hn
    change (openPathFlatPrecision (2 / 5) (N n + 1))⁻¹ (Fin.last (N n + 1)) 0 = _
    rw [hn]
    rfl
  · simp only [openPathTwoFifthsBoundaryPairCovariance, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    refine (hDiag'.comp hN).congr' ?_
    filter_upwards [hSize] with n hn
    change (openPathFlatPrecision (2 / 5) (N n + 1))⁻¹ (Fin.last (N n + 1)) (Fin.last (N n + 1)) = _
    rw [hn]
    rfl

theorem tendsto_openPathFlatLinearTiltedIncrementLaw_boundaryPair
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
        (a n • openPathBoundaryDifference (m n))).map openPathBoundaryPair) atTop
      (𝓝 (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryPairMean a₀)
        openPathTwoFifthsBoundaryPairCovariance)) := by
  let r : ℝ := 2 / 5
  let A (n : ℕ) := (((openPathFlatPrecision r (m n))⁻¹).submatrix
    (openPathBoundaryIndex (m n)) (openPathBoundaryIndex (m n)))
  let v (n : ℕ) := a n • openPathBoundaryDifference (m n)
  let u (n : ℕ) := gaussianCoordinateMap (openPathBoundaryIndex (m n)) (openPathFlatLinearTiltShift r (v n))
  let A₀ := openPathTwoFifthsBoundaryPairCovariance
  let u₀ := openPathTwoFifthsBoundaryPairMean a₀
  have hA (n : ℕ) : (A n).PosSemidef :=
    ((posDef_openPathFlatPrecision (by norm_num [r]) (by norm_num [r]) (m n)).inv.posSemidef).submatrix _
  have hA₀ : A₀.PosSemidef := Matrix.PosSemidef.one.smul openPathTwoFifthsBoundaryVariance_pos.le
  have hCov (i j : Fin 2) : Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j)) :=
    tendsto_openPathTwoFifthsBoundaryCovariance_of_length m hm i j
  have hu (n : ℕ) (i : Fin 2) : u n i = a n * (A n i 0 - A n i 1) := by
    rw [show u n i = gaussianCoordinateMap (openPathBoundaryIndex (m n)) (openPathFlatLinearTiltShift r (v n)) i from rfl,
      gaussianCoordinateMap_apply]
    unfold openPathFlatLinearTiltShift v openPathBoundaryDifference
    change ((openPathFlatPrecision r (m n))⁻¹ *ᵥ
      (a n • (Pi.single 0 1 - Pi.single (Fin.last (m n)) 1))) (openPathBoundaryIndex (m n) i) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp only [A, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.col_apply, Matrix.submatrix_apply,
      openPathBoundaryIndex, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  have huT : Tendsto u atTop (𝓝 u₀) := by
    have h : Tendsto (fun n : ℕ ↦ fun i ↦ u n i) atTop (𝓝 fun i ↦ u₀ i) := tendsto_pi_nhds.mpr fun i ↦ by
      have hi := ha.mul ((hCov i 0).sub (hCov i 1))
      simp_rw [hu]
      fin_cases i <;> simpa [A₀, openPathTwoFifthsBoundaryPairCovariance, u₀, openPathTwoFifthsBoundaryPairMean,
        Matrix.one_apply, mul_neg] using hi
    have h' := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp h
    exact h'
  have h := tendsto_multivariateGaussianProbabilityLaw_of_entries u u₀ huT A A₀ hA hA₀ hCov
  refine h.congr fun n ↦ ?_
  exact (openPathFlatLinearTiltedIncrementLaw_map_boundaryPair (q := r) (by norm_num [r]) (by norm_num [r])
    (v n)).symm

end NHBandPoisson
