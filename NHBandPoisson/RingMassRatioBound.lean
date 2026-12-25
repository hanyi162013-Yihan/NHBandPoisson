module

public import NHBandPoisson.GammaAdjugateNumerator
public import NHBandPoisson.IncrementNorm

/-! The maximum absolute log-mass increment controls the adjacency
shares and is a Lipschitz tilt of the increment density. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def maxRingLogMassIncrement (v : BandVector W ℓ) : ℝ :=
  ‖logMassIncrements (fun b ↦ Real.log (blockMass v b))‖

theorem measurable_maxRingLogMassIncrement : Measurable (maxRingLogMassIncrement (W := W) (ℓ := ℓ)) := by
  unfold maxRingLogMassIncrement logMassIncrements blockMass
  apply Measurable.norm
  apply measurable_pi_iff.mpr
  intro b
  fun_prop

theorem rowSupportMass_eq_neighborhoodMass (hW : 0<W) (hℓ : 3≤ℓ)
    (i : Site W ℓ) (v : BandVector W ℓ) :
    (∑ j : AdjacentRowColumns Adjacent i, ‖v j.val‖^2)=neighborhoodMass v i.1 := by
  have h := rowComponentVariance_eq_mass hℓ i v
  unfold rowComponentVariance at h
  simp only [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_ofNat,NNReal.coe_natCast,NNReal.coe_sum,
    NNReal.coe_pow,coe_nnnorm] at h
  rw [← div_eq_inv_mul] at h
  exact (div_left_inj' (by positivity : (6:ℝ)*W≠0)).mp h

theorem neighborhoodMass_le_maxRingLogMassIncrement (v : BandVector W ℓ)
    (hv : ∀ b, 0<blockMass v b) (b : Fin ℓ) :
    neighborhoodMass v b ≤ 3*Real.exp (maxRingLogMassIncrement v)*blockMass v b := by
  let μ := blockMass v
  let x (k : Fin ℓ) := Real.log (μ k)
  let y := logMassIncrements x
  let M := ‖y‖
  have hM (k : Fin ℓ) : |y k|≤M := by
    have h := (pi_norm_le_iff_of_nonneg (x := y) (norm_nonneg y)).mp (le_rfl : ‖y‖≤‖y‖) k
    simpa only [Real.norm_eq_abs] using h
  have hplus : μ (finRotate ℓ b)≤Real.exp M*μ b := by
    have h : x (finRotate ℓ b)-x b≤M := (le_abs_self _).trans (hM b)
    have he := Real.exp_le_exp.mpr h
    unfold x at he
    rw [Real.exp_sub,Real.exp_log (hv _),Real.exp_log (hv _)] at he
    exact (div_le_iff₀ (hv b)).mp he
  have hminus : μ ((finRotate ℓ).symm b)≤Real.exp M*μ b := by
    have heq : x ((finRotate ℓ).symm b)-x b= -y ((finRotate ℓ).symm b) := by
      unfold y logMassIncrements
      rw [Equiv.apply_symm_apply]
      ring
    have h : x ((finRotate ℓ).symm b)-x b≤M := by
      rw [heq]
      exact (neg_le_abs _).trans (hM _)
    have he := Real.exp_le_exp.mpr h
    unfold x at he
    rw [Real.exp_sub,Real.exp_log (hv _),Real.exp_log (hv _)] at he
    exact (div_le_iff₀ (hv b)).mp he
  have hself : μ b≤Real.exp M*μ b := le_mul_of_one_le_left (hv b).le (Real.one_le_exp (norm_nonneg _))
  change μ ((finRotate ℓ).symm b)+μ b+μ (finRotate ℓ b)≤3*Real.exp M*μ b
  linarith only [hplus,hminus,hself]

end NHBandPoisson
