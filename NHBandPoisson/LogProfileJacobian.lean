module

public import NHBandPoisson.AlignedJacobian
public import NHBandPoisson.BlockChartVolume

/-! Express the conditional Jacobian and energy in pinned log-mass coordinates. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix ComplexConjugate

namespace NHBandPoisson

variable {W k : ℕ}

/-- Unnormalized masses in the log chart, with the initial block's mass one. -/
noncomputable def pinnedProfileMass (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons 1 (fun j ↦ Real.exp (y j))

theorem continuous_pinnedProfileMass : Continuous (pinnedProfileMass (k := k)) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp only [pinnedProfileMass, Fin.cons_zero]
    exact continuous_const
  · simp only [pinnedProfileMass, Fin.cons_succ]
    exact Real.continuous_exp.comp (continuous_apply b)

theorem blockMass_smul (a : ℂ) (v : BandVector W (k + 1)) (b : Fin (k + 1)) :
    blockMass (a • v) b = ‖a‖ ^ 2 * blockMass v b := by
  simp only [blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem log_blockMass_eq_pinnedLog (v : BandVector W (k + 1))
    (b : Fin (k + 1)) :
    Real.log (blockMass v b) =
      Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) 0 (logMassProfile v) b + Real.log (blockMass v 0) := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp
  · simp only [Fin.cons_succ, logMassProfile]
    ring

theorem logMassIncrements_eq_pinnedProfile (v : BandVector W (k + 1)) :
    logMassIncrements (fun b ↦ Real.log (blockMass v b)) =
      logMassIncrements (Fin.cons (0 : ℝ) (logMassProfile v)) := by
  funext b
  rw [logMassIncrements, logMassIncrements, log_blockMass_eq_pinnedLog v (finRotate (k + 1) b),
    log_blockMass_eq_pinnedLog v b]
  ring

theorem expectedInvariantJacobian_eq_logProfile (z : ℂ) (a : Fin W)
    (v : BandVector W (k + 1)) (hv : ∀ b, 0 < blockMass v b) :
    expectedInvariantJacobian z v =
      expectedInvariantJacobian z (alignedVector a (pinnedProfileMass (logMassProfile v))) := by
  let m := blockMass v 0
  let c : ℂ := ((Real.sqrt m : ℂ))⁻¹
  have hm : 0 < m := hv 0
  have hms : 0 < Real.sqrt m := Real.sqrt_pos_of_pos hm
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hms.ne')
  have hmass : blockMass (c • v) = pinnedProfileMass (logMassProfile v) := by
    have hcoeff : ‖c‖ ^ 2 = m⁻¹ := by
      unfold c
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hms, inv_pow, Real.sq_sqrt hm.le]
    funext b
    rw [blockMass_smul, hcoeff]
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · change m⁻¹ * m = 1
      exact inv_mul_cancel₀ hm.ne'
    · simp only [pinnedProfileMass, Fin.cons_succ, logMassProfile, Real.exp_sub,
        Real.exp_log (hv _), div_eq_mul_inv]
      exact mul_comm _ _
  rw [← expectedInvariantJacobian_smul z hc v, expectedInvariantJacobian_eq_aligned z a (c • v), hmass]

theorem measurable_expectedInvariantJacobian :
    Measurable (fun p : ℂ × BandVector W (k + 1) ↦ expectedInvariantJacobian p.1 p.2) := by
  let L (p : (ℂ × BandVector W (k + 1)) × BandMatrix W (k + 1)) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(matrixRegression p.1.2 (p.1.1 • p.1.2) p.2 - p.1.1 • 1).charpoly.coeff 1‖ ^ 2)
  suffices h : Measurable L from h.lintegral_prod_right'
  unfold L
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.pow_const
  apply Measurable.norm
  apply (continuous_charpoly_coeff 1).measurable.comp
  apply Measurable.of_eval_matrix
  intro r c
  simp only [matrixRegression, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply]
  apply Measurable.sub
  · apply ((continuous_snd.matrix_elem r c).measurable).add
    apply Finset.measurable_fun_sum
    intro b _
    simp only [actionCorrectionTerm, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, keepBlocks,
      directionLengthSq, Pi.sub_apply, Matrix.mulVec, dotProduct]
    by_cases hb : r.1 = b
    · simp only [ite_eq_left hb]
      fun_prop
    · simp only [ite_eq_right hb, mul_zero, zero_mul]
      exact measurable_const
  · exact (((continuous_fst.comp continuous_fst).smul continuous_const).matrix_elem r c).measurable

theorem measurable_logMassProfile : Measurable (logMassProfile (W := W) (k := k)) := by
  apply Measurable.of_eval
  intro b
  have hc (j : Fin (k + 1)) : Continuous (fun v : BandVector W (k + 1) ↦ blockMass v j) := by
    unfold blockMass
    fun_prop
  exact (Real.measurable_log.comp (hc b.succ).measurable).sub
    (Real.measurable_log.comp (hc 0).measurable)

end NHBandPoisson
