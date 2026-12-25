module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowIndependence

/-! Each half-line Gaussian law has first-order autoregressive innovations. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace NHBandPoisson

theorem openPathTwoFifthsHalfLineGreen_succ_of_le {i j : ℕ} (h : j ≤ i) :
    openPathTwoFifthsHalfLineGreen (i + 1) j =
      openPathTwoFifthsBoundaryRoot * openPathTwoFifthsHalfLineGreen i j := by
  unfold openPathTwoFifthsHalfLineGreen
  dsimp only
  rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right (by omega : j ≤ i + 1),
    show i + 1 - j = i - j + 1 by omega, show i + 1 + j = i + j + 1 by omega, pow_succ, pow_succ]
  ring

def openPathTwoFifthsBoundaryInnovationVariance : ℝ :=
  openPathTwoFifthsInteriorGreenCoefficient * (1 - openPathTwoFifthsBoundaryRoot ^ 2)

theorem openPathTwoFifthsBoundaryInnovationVariance_pos :
    0 < openPathTwoFifthsBoundaryInnovationVariance := by
  have h := abs_lt.mp openPathTwoFifthsBoundaryRoot_abs_lt_one
  unfold openPathTwoFifthsBoundaryInnovationVariance openPathTwoFifthsInteriorGreenCoefficient
  apply mul_pos (by positivity)
  have hLow : 0 < 1 + openPathTwoFifthsBoundaryRoot := by linarith only [h.1]
  nlinarith only [mul_pos (sub_pos.mpr h.2) hLow]

theorem openPathTwoFifthsHalfLineGreen_succ_diagonal (i : ℕ) :
    openPathTwoFifthsHalfLineGreen (i + 1) (i + 1) -
      openPathTwoFifthsBoundaryRoot * openPathTwoFifthsHalfLineGreen (i + 1) i =
        openPathTwoFifthsBoundaryInnovationVariance := by
  unfold openPathTwoFifthsBoundaryInnovationVariance
  rw [openPathTwoFifthsHalfLineGreen_succ_of_le le_rfl]
  unfold openPathTwoFifthsHalfLineGreen
  simp only [Nat.dist_self, pow_zero, mul_one]
  rw [show i + 1 + (i + 1) = i + i + 2 by omega, pow_add]
  ring

def openPathBoundaryPredecessor {d : ℕ} (j : Fin d) : Fin d :=
  ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩

def openPathTwoFifthsBoundaryInnovation {d : ℕ} (j : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  if (j : ℕ) = 0 then EuclideanSpace.proj j else
    EuclideanSpace.proj j - openPathTwoFifthsBoundaryRoot • EuclideanSpace.proj (openPathBoundaryPredecessor j)

theorem openPathTwoFifthsBoundaryInnovation_apply {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    openPathTwoFifthsBoundaryInnovation j x = if (j : ℕ) = 0 then x j else
      x j - openPathTwoFifthsBoundaryRoot * x (openPathBoundaryPredecessor j) := by
  unfold openPathTwoFifthsBoundaryInnovation
  split <;> rfl

def openPathTwoFifthsBoundaryInnovationLaw (a : ℝ) (j : ℕ) : Measure ℝ :=
  if j = 0 then gaussianReal (a * openPathTwoFifthsBoundaryVariance) openPathTwoFifthsBoundaryVariance.toNNReal
  else gaussianReal 0 openPathTwoFifthsBoundaryInnovationVariance.toNNReal

theorem isProbabilityMeasure_openPathTwoFifthsBoundaryInnovationLaw (a : ℝ) (j : ℕ) :
    IsProbabilityMeasure (openPathTwoFifthsBoundaryInnovationLaw a j) := by
  unfold openPathTwoFifthsBoundaryInnovationLaw
  split <;> infer_instance

theorem map_openPathTwoFifthsBoundarySideLaw_innovations (d : ℕ) (a : ℝ) :
    (multivariateGaussian (openPathTwoFifthsBoundarySideMean d a)
      (openPathTwoFifthsBoundarySideCovariance d)).map
        (fun x j ↦ openPathTwoFifthsBoundaryInnovation j x) =
      Measure.pi (fun j : Fin d ↦ openPathTwoFifthsBoundaryInnovationLaw a j) := by
  let A := openPathTwoFifthsBoundarySideCovariance d
  let u := openPathTwoFifthsBoundarySideMean d a
  let μ := multivariateGaussian u A
  let r := openPathTwoFifthsBoundaryRoot
  let E (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) := x i
  let D := openPathTwoFifthsBoundaryInnovation (d := d)
  let P := openPathBoundaryPredecessor (d := d)
  have hA : A.PosSemidef := (posSemidef_openPathTwoFifthsBoundaryWindowCovariance d).submatrix
    (fun j ↦ (0, j))
  let : IsGaussian μ := by unfold μ; infer_instance
  have hG : HasGaussianLaw (fun x j ↦ D j x) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi D)
  have hEval (i : Fin d) : HasGaussianLaw (E i) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.proj i)
  have hMem (i : Fin d) : MemLp (E i) 2 μ := (hEval i).memLp_two
  have hCov (i j : Fin d) : cov[E i, E j; μ] = openPathTwoFifthsHalfLineGreen i j :=
    covariance_eval_multivariateGaussian hA i j
  have hP (j : Fin d) (hj : (j : ℕ) ≠ 0) : (j : ℕ) = (P j : ℕ) + 1 := by
    change j.val = j.val - 1 + 1
    omega
  have hD (j : Fin d) (hj : (j : ℕ) ≠ 0) :
      (D j : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ E j x - r * E (P j) x := by
    funext x
    exact (openPathTwoFifthsBoundaryInnovation_apply j x).trans (ite_eq_right hj)
  have hD0 (j : Fin d) (hj : (j : ℕ) = 0) : (D j : EuclideanSpace ℝ (Fin d) → ℝ) = E j := by
    funext x
    exact (openPathTwoFifthsBoundaryInnovation_apply j x).trans (ite_eq_left hj)
  have hDCov (i j : Fin d) (hj : (j : ℕ) ≠ 0) :
      cov[D j, E i; μ] = openPathTwoFifthsHalfLineGreen j i -
        r * openPathTwoFifthsHalfLineGreen (P j) i := by
    rw [hD j hj, covariance_fun_sub_left (hMem _) ((hMem _).const_mul _) (hMem _),
      covariance_const_mul_left, hCov, hCov]
  have hEarlier (i j : Fin d) (h : i < j) : cov[D j, E i; μ] = 0 := by
    have hj : (j : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt h)
    have hlt : (i : ℕ) < (j : ℕ) := h
    have hle : (i : ℕ) ≤ (P j : ℕ) := by have he := hP j hj; omega
    rw [hDCov i j hj, hP j hj, openPathTwoFifthsHalfLineGreen_succ_of_le hle]
    exact sub_self _
  have hOrth (i j : Fin d) (h : i < j) : cov[D j, D i; μ] = 0 := by
    by_cases hi : (i : ℕ) = 0
    · rw [hD0 i hi, hEarlier i j h]
    rw [hD i hi, covariance_fun_sub_right (hG.eval j).memLp_two (hMem _) ((hMem _).const_mul _),
      covariance_const_mul_right, hEarlier i j h, hEarlier (P i) j ((Nat.sub_le _ _).trans_lt h)]
    ring
  have hInd := hG.iIndepFun_of_covariance_eq_zero fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [covariance_comm]
      exact hOrth i j h
    · exact hOrth j i h
  rw [hInd.map_fun_eq_pi_map (fun i ↦ (D i).continuous.measurable.aemeasurable)]
  congr 1
  funext i
  have hMean (j : Fin d) : ∫ x, E j x ∂μ = a * openPathTwoFifthsBoundaryVariance * r ^ (j : ℕ) := by
    change ∫ x, EuclideanSpace.proj j x ∂μ = _
    have hI : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
      IsGaussian.integrable_id
    rw [(EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_id_comm hI]
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ x, x ∂multivariateGaussian u A) = _
    rw [integral_id_multivariateGaussian]
    change u j = _
    simp only [u, openPathTwoFifthsBoundarySideMean, openPathBoundaryWindowSide, gaussianCoordinateMap_apply,
      openPathTwoFifthsBoundaryWindowMean, ite_true,
      openPathTwoFifthsHalfLineGreen_zero_right]
    ring
  change μ.map (D i) = openPathTwoFifthsBoundaryInnovationLaw a i
  rw [(hG.eval i).map_eq_gaussianReal, openPathTwoFifthsBoundaryInnovationLaw]
  by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_left hi, hD0 i hi, hMean, ← covariance_self (hEval i).aemeasurable, hCov,
      hi, pow_zero, mul_one, openPathTwoFifthsHalfLineGreen_zero_right, pow_zero, mul_one]
  rw [ite_eq_right hi]
  have hDM : ∫ x, D i x ∂μ = 0 := by
    rw [hD i hi, integral_sub (hEval i).integrable ((hEval (P i)).integrable.const_mul _),
      integral_const_mul, hMean, hMean, hP i hi, pow_succ]
    ring
  have hDV : Var[D i; μ] = openPathTwoFifthsBoundaryInnovationVariance := by
    rw [← covariance_self (D i).continuous.measurable.aemeasurable]
    conv_lhs => arg 2; rw [hD i hi]
    rw [covariance_fun_sub_right (hG.eval i).memLp_two (hMem _) ((hMem _).const_mul _),
      covariance_const_mul_right, hEarlier (P i) i (by change i.val - 1 < i.val; omega),
      mul_zero, sub_zero, hDCov i i hi, hP i hi,
      openPathTwoFifthsHalfLineGreen_symm (P i) ((P i : ℕ) + 1),
      openPathTwoFifthsHalfLineGreen_succ_diagonal]
  rw [hDM, hDV]

end NHBandPoisson
