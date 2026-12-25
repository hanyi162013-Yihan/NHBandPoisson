module

public import NHBandPoisson.CrossoverConeHeatDensityBound
public import NHBandPoisson.CrossoverConeLogSpectrumContinuity
public import NHBandPoisson.CrossoverConeActualMarkovJoint

/-! The free heat density is jointly measurable on the ambient matrix
space and jointly continuous on pairs of positive-definite states. -/

public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ

private theorem isUnit_crossoverPositiveConeCholeskyFactor (k : ℕ) (P : P[k+1]) :
    IsUnit (crossoverPositiveConeCholeskyFactor k P) := by
  exact isUnit_of_mul_isUnit_left ((crossoverPositiveConeCholeskyFactor_gram k P).symm ▸ P.property.isUnit)

private theorem continuous_inv_crossoverPositiveConeCholeskyFactor (k : ℕ) :
    Continuous (fun P : P[k+1] ↦ (crossoverPositiveConeCholeskyFactor k P)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  apply (continuousAt_matrix_inv _ ?_).comp
    (continuous_crossoverPositiveConeCholeskyFactor k).continuousAt
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_crossoverPositiveConeCholeskyFactor k P)
  simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ (isUnit_iff_ne_zero.mp h))

private theorem continuous_crossoverConeInverseFactorCongruence (k : ℕ) :
    Continuous (fun p : P[k+1] × M[k+1] ↦
      crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k p.1)⁻¹ p.2) := by
  let A (p : P[k+1] × M[k+1]) := (crossoverPositiveConeCholeskyFactor k p.1)⁻¹
  have hA : Continuous A := (continuous_inv_crossoverPositiveConeCholeskyFactor k).comp continuous_fst
  change Continuous (fun p : P[k+1] × M[k+1] ↦ (A p*p.2)*(A p)ᴴ)
  exact (hA.matrix_mul continuous_snd).matrix_mul hA.matrix_conjTranspose

set_option maxHeartbeats 1500000 in
theorem continuous_crossoverConeIdentityHeatDensity (k : ℕ) (T : ℝ) :
    Continuous (fun Q : P[k+1] ↦ crossoverConeIdentityHeatDensity k T Q.val) := by
  let c := ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1))
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (by
    unfold crossoverConeRadialVolumeScale
    exact div_pos (by positivity) (ginibreWeylGaussianMass_pos _))).ne'
  have h : Continuous (fun Q : P[k+1] ↦ ((0:V[k+1]),crossoverConeSortedLogSpectrum Q.val)) :=
    continuous_const.prodMk (continuous_crossoverConeSortedLogSpectrum (k+1))
  let K (p : V[k+1] × V[k+1]) : ℝ := crossoverConeContinuousRadialHeatKernel T p.1 p.2
  have hK : Continuous K := continuous_crossoverConeContinuousRadialHeatKernel (k := k+1) T
  have hL : Continuous (fun Q : P[k+1] ↦ ENNReal.ofReal (K (0,crossoverConeSortedLogSpectrum Q.val))) :=
    ENNReal.continuous_ofReal.comp (hK.comp h)
  have hMul : Continuous (fun a : ℝ≥0∞ ↦ c⁻¹ * a) :=
    ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hc)
  change Continuous (fun Q : P[k+1] ↦ c⁻¹ * ENNReal.ofReal (K (0,crossoverConeSortedLogSpectrum Q.val)))
  exact hMul.comp hL

theorem measurable_crossoverConeHeatTransitionDensity_joint (k : ℕ) (T : ℝ) :
    Measurable (fun p : P[k+1] × M[k+1] ↦ crossoverConeHeatTransitionDensity k T p.1 p.2) := by
  apply (measurable_crossoverConeIdentityHeatDensity k T).comp
  let A (p : P[k+1] × M[k+1]) := (crossoverPositiveConeCholeskyFactor k p.1)⁻¹
  have hA : Measurable A := (continuous_inv_crossoverPositiveConeCholeskyFactor k).measurable.comp measurable_fst
  change Measurable (fun p : P[k+1] × M[k+1] ↦ (A p*p.2)*(A p)ᴴ)
  have hAH : Measurable (fun p ↦ (A p)ᴴ) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp hA.eval_matrix
  exact measurable_matrixMul_complex (measurable_matrixMul_complex hA measurable_snd) hAH

private def crossoverConeInverseFactorCongruencePositive (k : ℕ) (p : P[k+1] × P[k+1]) : P[k+1] := by
  let A := (crossoverPositiveConeCholeskyFactor k p.1)⁻¹
  refine ⟨crossoverConeFactorCongruence A p.2.val,?_⟩
  have hA : IsUnit A := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_crossoverPositiveConeCholeskyFactor k p.1)
  change (A*p.2.val*star A).PosDef
  exact (hA.posDef_star_right_conjugate_iff (x := p.2.val)).mpr p.2.property

private theorem continuous_crossoverConeInverseFactorCongruencePositive (k : ℕ) :
    Continuous (crossoverConeInverseFactorCongruencePositive k) := by
  let G (p : P[k+1] × P[k+1]) : P[k+1] × M[k+1] := (p.1,p.2.val)
  have hG : Continuous G := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hInd : Topology.IsInducing (Subtype.val : P[k+1] → M[k+1]) := .subtypeVal
  apply hInd.continuous_iff.mpr
  change Continuous ((fun p : P[k+1] × M[k+1] ↦
    crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k p.1)⁻¹ p.2) ∘ G)
  exact (continuous_crossoverConeInverseFactorCongruence k).comp hG

theorem continuous_crossoverConeHeatTransitionDensity_joint (k : ℕ) (T : ℝ) :
    Continuous (fun p : P[k+1] × P[k+1] ↦ crossoverConeHeatTransitionDensity k T p.1 p.2.val) := by
  change Continuous ((fun Q : P[k+1] ↦ crossoverConeIdentityHeatDensity k T Q.val) ∘
    crossoverConeInverseFactorCongruencePositive k)
  exact (continuous_crossoverConeIdentityHeatDensity k T).comp
    (continuous_crossoverConeInverseFactorCongruencePositive k)

theorem crossoverConeIdentityHeatDensity_pos {T : ℝ} (hT : 0<T) (k : ℕ) (Q : M[k+1]) :
    0 < crossoverConeIdentityHeatDensity k T Q := by
  unfold crossoverConeIdentityHeatDensity
  apply ENNReal.mul_pos
  · simp
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    rw [crossoverConeContinuousRadialHeatKernel_identity_factor,
      crossoverConeContinuousRadialHeatKernel_zero]
    have hB : 0 < ginibreWeylGaussianMass (k+1) := ginibreWeylGaussianMass_pos _
    have hW := crossoverConeWeylRatio_pos (crossoverConeSortedLogSpectrum Q)
    positivity

theorem crossoverConeIdentityHeatDensity_ne_top {T : ℝ} (hT : 0<T) (k : ℕ) (Q : M[k+1]) :
    crossoverConeIdentityHeatDensity k T Q ≠ ⊤ := by
  have hBound : crossoverConeIdentityHeatDensity k T Q ≤ crossoverConeIdentityHeatDensity k T 1 := by
    unfold crossoverConeIdentityHeatDensity
    rw [crossoverConeSortedLogSpectrum_one]
    gcongr
    exact crossoverConeContinuousRadialHeatKernel_identity_le_return hT _
  rw [crossoverConeIdentityHeatDensity_one hT k] at hBound
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound

end NHBandPoisson
