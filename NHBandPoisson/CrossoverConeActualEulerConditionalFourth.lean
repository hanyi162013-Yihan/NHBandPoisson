module

public import NHBandPoisson.CrossoverConeActualEulerInversePathBound
public import NHBandPoisson.CrossoverBrownianShearMoments
public import NHBandPoisson.CrossoverCholeskyDiagonalExpMoment
public import NHBandPoisson.CrossoverFreeCholeskyJointTangentRow

/-! The normalized shear has a fourth-moment bound conditional on the
previous triangular path and the new log diagonal. The normalized
diagonal has uniform exponential moments for bounded times. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k × Fin 2))

theorem exists_lintegral_norm_fourth_crossoverFreeCholeskyShearFiber_unit_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X[k]) (b : P),
      (∫⁻ z : V[k], ENNReal.ofReal (‖z‖ ^ 4)
        ∂(crossoverFreeCholeskyShearFiber k zero_lt_one (x,b) : Measure V[k])) ≤
        ENNReal.ofReal (C * (1 + (Real.exp ‖b‖ * ‖crossoverCholeskyInverseWeightPath k x‖) ^ 4)) := by
  obtain ⟨C,hC,hMesh⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k
    (t := (1:ℝ)/2) (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  intro x b
  let M := Real.exp ‖b‖ * ‖crossoverCholeskyInverseWeightPath k x‖
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨hI,hBd⟩ := integrable_norm_fourth_of_weak_uniform_bound
    (tendsto_crossoverFreeCholeskyShearFiber k zero_lt_one (x,b))
    (Eventually.of_forall fun m ↦ hMesh hM (fun u ↦ crossoverTriangularShearWeight k ((x,b),u))
      (norm_crossoverTriangularShearWeight_le_inverseWeightPath k x b) m)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply hBd.trans
  change C * (M^2*(4*((1:ℝ)/2)/3)+1)^2 ≤ 2*C*(1+M^4)
  rw [show 2*C*(1+M^4) = C*(2*(1+M^4)) by ring]
  apply mul_le_mul_of_nonneg_left _ hC.le
  nlinarith only [sq_nonneg (M^2-1), sq_nonneg M, sq_nonneg (M^2)]

theorem integrable_exp_norm_crossoverCholeskyDiagonalFreePathLaw (T v : ℝ)
    (hT : 0 ≤ T) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun b : P ↦ Real.exp (a*‖b‖)) (crossoverCholeskyDiagonalFreePathLaw T v : Measure P) := by
  let μ := (crossoverCholeskyDiagonalBridgeLaw T : Measure P)
  let ν := (crossoverCholeskyDiagonalEndpointLaw T v : Measure ℝ)
  let F (b : P) := Real.exp (a*‖b‖)
  have hF : Continuous F := by unfold F; fun_prop
  have hν : Integrable (fun y : ℝ ↦ Real.exp (a*|y|)) ν := by
    change Integrable _ (gaussianReal (T*v) (T/4).toNNReal)
    refine ((integrable_exp_mul_gaussianReal a).add (integrable_exp_mul_gaussianReal (-a))).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg hy, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  rw [crossoverCholeskyDiagonalFreePathLaw_eq_bridge_plus_endpoint hT,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  apply (integrable_map_measure hF.aestronglyMeasurable continuous_openBulkPathFromEndpoint.measurable.aemeasurable).mpr
  refine ((integrable_exp_norm_crossoverCholeskyDiagonalBridgeLaw T a).mul_prod hν).mono'
    ((hF.comp continuous_openBulkPathFromEndpoint).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  change ‖Real.exp (a*‖p.1+p.2 • unitIntervalTime‖)‖ ≤ Real.exp (a*‖p.1‖)*Real.exp (a*|p.2|)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_unitIntervalTime,Real.norm_eq_abs,mul_one])

theorem exists_lintegral_exp_norm_crossoverCholeskyNormalizedDiagonalFamily_le (v : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      (∫⁻ b : P, ENNReal.ofReal (Real.exp (a*‖b‖))
        ∂(crossoverCholeskyNormalizedDiagonalFamily v t : Measure P)) ≤ C := by
  let μ := (crossoverCholeskyDiagonalFreePathLaw 1 0 : Measure P)
  let F (b : P) := Real.exp (a*‖b‖)
  have hF : Continuous F := by unfold F; fun_prop
  let C := ENNReal.ofReal (Real.exp (a*|v|)) * ∫⁻ b, ENNReal.ofReal (F b) ∂μ
  have hFin : (∫⁻ b, ENNReal.ofReal (F b) ∂μ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_norm_crossoverCholeskyDiagonalFreePathLaw 1 0 zero_le_one ha)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin,?_⟩
  intro t ht h₁
  let G (b : P) := b + (Real.sqrt t*v) • unitIntervalTime
  have hG : Measurable G := measurable_id.add_const _
  have hLaw : (crossoverCholeskyNormalizedDiagonalFamily v t : Measure P) = μ.map G := by
    unfold μ crossoverCholeskyDiagonalFreePathLaw crossoverCholeskyNormalizedDiagonalFamily
    simp only [ProbabilityMeasure.toMeasure_map, mul_zero, zero_smul, add_zero]
    rw [Measure.map_map hG (by fun_prop)]
    rfl
  rw [hLaw, lintegral_map hF.measurable.ennreal_ofReal hG]
  unfold C
  rw [← lintegral_const_mul _ hF.measurable.ennreal_ofReal]
  apply lintegral_mono
  intro b
  change ENNReal.ofReal (F (G b)) ≤ ENNReal.ofReal (Real.exp (a*|v|)) * ENNReal.ofReal (F b)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold F
  rw [← Real.exp_add,← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha
  have hSqrt : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt h₁
  calc
    ‖G b‖ ≤ ‖b‖ + Real.sqrt t * |v| := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_smul,norm_unitIntervalTime,mul_one,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ |v| + ‖b‖ := by
      rw [add_comm]
      exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hSqrt) _

end NHBandPoisson
