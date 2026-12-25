module

public import NHBandPoisson.EntropyPowerGaussianLaw
public import NHBandPoisson.PowerMomentCovarianceNondegenerate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Entropy adds an independent score direction to any finite set
of distinct power orders of at least two. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Matrix Polynomial Topology

namespace NHBandPoisson

theorem eqOn_Ioi_of_ae_eq_unitExp {f g : ℝ → ℝ}
    (h : f =ᵐ[expMeasure 1] g) (hf : Continuous f) (hg : Continuous g) :
    EqOn f g (Ioi 0) := by
  have hM : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
    ENNReal.measurable_ofReal.comp measurable_id.neg.exp
  have h' : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi 0)), f x = g x := by
    rw [unitExpMeasure_eq_restrict_withDensity] at h
    change ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-x))), f x = g x at h
    exact ((ae_withDensity_iff hM).mp h).mono fun x hx ↦ hx
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  exact Measure.eqOn_open_of_ae_eq h' isOpen_Ioi hf.continuousOn hg.continuousOn

theorem not_differentiableWithinAt_mul_log_Ioi_zero :
    ¬ DifferentiableWithinAt ℝ (fun x : ℝ ↦ x * Real.log x) (Ioi 0) 0 := by
  apply not_differentiableWithinAt_of_deriv_tendsto_atBot_Ioi (fun x : ℝ ↦ x * Real.log x)
  have h : (deriv (fun x : ℝ ↦ x * Real.log x)) =ᶠ[𝓝[>] 0] (fun x ↦ Real.log x + 1) := by
    apply eventuallyEq_nhdsWithin_of_eqOn
    intro x hx
    exact Real.deriv_mul_log (ne_of_gt hx)
  simp only [tendsto_congr' h, tendsto_atBot_add_const_right, Real.tendsto_log_nhdsGT_zero]

set_option maxHeartbeats 1700000 in
theorem posDef_sphericalEntropyPowerCovariance {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : Injective p) (hOrder : ∀ i, 2 ≤ p i) :
    (sphericalEntropyPowerCovariance p).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(posSemidef_sphericalEntropyPowerCovariance p).isHermitian, ?_⟩
  intro v hv
  let g := exponentialEntropyPowerScore p
  let F := exponentialScoreProjection g v
  rw [star_trivial, ← exponentialScoreCovariance_entropyPower,
    ← integral_exponentialScoreProjection_sq (memLp_exponentialEntropyPowerScore_two p)]
  change 0 < ∫ x, F x ^ 2 ∂expMeasure 1
  by_contra! h
  have hNonneg (x : ℝ) : 0 ≤ F x ^ 2 := sq_nonneg _
  have hZero : (∫ x, F x ^ 2 ∂expMeasure 1) = 0 := le_antisymm h (integral_nonneg hNonneg)
  have hCont : Continuous F := continuous_exponentialScoreProjection (continuous_exponentialEntropyPowerScore p) v
  have hLp : MemLp F 2 (expMeasure 1) :=
    memLp_exponentialScoreProjection_two (memLp_exponentialEntropyPowerScore_two p) v
  have hSq := (memLp_two_iff_integrable_sq hCont.aestronglyMeasurable).mp hLp
  have hZ := (integral_eq_zero_iff_of_nonneg hNonneg hSq).mp hZero
  have hAe : F =ᵐ[expMeasure 1] (fun _ ↦ 0) := by
    filter_upwards [hZ] with x hx
    change F x ^ 2 = 0 at hx
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hx
  have hOn := eqOn_Ioi_of_ae_eq_unitExp hAe hCont continuous_const
  have hClosure : closure (Ioi (0 : ℝ)) ⊆ {x | F x = 0} :=
    closure_minimal hOn (isClosed_eq hCont continuous_const)
  have h0 : F 0 = 0 := hClosure (by rw [closure_Ioi]; exact le_rfl)
  let a := v none
  let c := sphericalEntropyDeficitLimit
  let P : ℝ[X] := ∑ i, C (v (some i)) * exponentialPowerScorePolynomial (p i)
  let Q := C a * (-C c - C (c + 1) * (X - 1)) + P
  have hQ (x : ℝ) : F x = a * (x * Real.log x) + Q.eval x := by
    simp only [F, exponentialScoreProjection, Fintype.sum_option, g, exponentialEntropyPowerScore,
      exponentialEntropyScore, Q, P, eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_X, eval_one,
      eval_finsetSum, eval_exponentialPowerScorePolynomial, a, c]
    ring
  have ha : a = 0 := by
    by_contra ha
    have hSol (x : ℝ) (hx : F x = 0) : x * Real.log x = -Q.eval x / a := by
      apply (eq_div_iff ha).mpr
      rw [hQ] at hx
      linear_combination hx
    have hD : DifferentiableWithinAt ℝ (fun x : ℝ ↦ -Q.eval x / a) (Ioi 0) 0 :=
      (Q.differentiableAt.neg.div_const a).differentiableWithinAt
    exact not_differentiableWithinAt_mul_log_Ioi_zero
      (hD.congr (fun x hx ↦ hSol x (hOn hx)) (hSol 0 h0))
  let u (i : I) := v (some i)
  have hu : u ≠ 0 := by
    intro hz
    apply hv
    funext j
    cases j with
    | none => exact ha
    | some i => exact congrFun hz i
  have hF : F = exponentialPowerScoreProjection p u := by
    funext x
    simp [F, exponentialScoreProjection, Fintype.sum_option, g, exponentialEntropyPowerScore,
      exponentialPowerScoreProjection, u, show v none = 0 from ha]
  have hP := (posDef_sphericalPowerMomentCovariance p hp hOrder).dotProduct_mulVec_pos hu
  rw [star_trivial, ← integral_exponentialPowerScoreProjection_sq, ← hF, hZero] at hP
  exact (lt_irrefl 0) hP

end NHBandPoisson
