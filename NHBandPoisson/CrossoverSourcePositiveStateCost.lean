module

public import NHBandPoisson.CrossoverSourcePositiveUniformNormalizedGram
public import NHBandPoisson.GinibreWeightedCovarianceTrace

/-! The continuum positive source cost is a continuous nonnegative
functional of the mean-normalized quadratic bridge state. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))

def crossoverSourcePositiveMassTrace {k : ℕ} (T : M[k]) (p : M[k] × M[k]) : ℂ :=
  (Tᴴ * p.1 * T * p.2⁻¹).trace

theorem continuousAt_crossoverSourcePositiveMassTrace_joint {k : ℕ} (p : M[k] × (M[k] × M[k]))
    (h : IsUnit p.2.2.det) :
    ContinuousAt (fun u : M[k] × (M[k] × M[k]) ↦
      crossoverSourcePositiveMassTrace u.1 u.2) p := by
  have hi : ContinuousAt (fun A : M[k] ↦ A⁻¹) p.2.2 := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h.ne_zero
  have hc : Continuous (fun u : M[k] × (M[k] × M[k]) ↦ u.1ᴴ * u.2.1 * u.1) :=
    (continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd.fst).matrix_mul continuous_fst
  exact continuous_id.matrix_trace.continuousAt.comp
    (hc.continuousAt.mul (hi.comp (f := fun u : M[k] × (M[k] × M[k]) ↦ u.2.2) continuous_snd.snd.continuousAt))

theorem continuousAt_crossoverSourcePositiveMassTrace {k : ℕ} (T : M[k]) (p : M[k] × M[k])
    (h : IsUnit p.2.det) : ContinuousAt (crossoverSourcePositiveMassTrace T) p :=
  (continuousAt_crossoverSourcePositiveMassTrace_joint (T,p) h).comp
    (continuous_const.prodMk continuous_id).continuousAt

def crossoverSourcePositiveStateTrace {k : ℕ} (T : M[k]) (x : X[k]) : C(unitInterval,ℂ) :=
  let F := crossoverSourcePositiveStateGram x
  ⟨fun t ↦ crossoverSourcePositiveMassTrace T (F t,F t),
    continuous_iff_continuousAt.mpr fun t ↦
      (continuousAt_crossoverSourcePositiveMassTrace T _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (crossoverSourcePositiveStateGram_posDef x t).isUnit)).comp (F.continuous.prodMk F.continuous).continuousAt⟩

theorem continuous_crossoverSourcePositiveStateTrace_joint {k : ℕ} :
    Continuous (fun p : M[k] × X[k] ↦ crossoverSourcePositiveStateTrace p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let A (p : (M[k] × X[k]) × unitInterval) := crossoverSourcePositiveStateGram p.1.2 p.2
  have hA : Continuous A :=
    ((continuous_crossoverSourcePositiveStateGram k).comp continuous_fst.snd).eval continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (continuousAt_crossoverSourcePositiveMassTrace_joint (p.1.1,(A p,A p))
      ((Matrix.isUnit_iff_isUnit_det _).mp (crossoverSourcePositiveStateGram_posDef p.1.2 p.2).isUnit)).comp
    (f := fun u ↦ (u.1.1,(A u,A u))) (continuous_fst.fst.prodMk (hA.prodMk hA)).continuousAt

theorem continuous_crossoverSourcePositiveStateTrace {k : ℕ} (T : M[k]) :
    Continuous (crossoverSourcePositiveStateTrace T) := by
  let f : M[k] × X[k] → C(unitInterval,ℂ) := fun q ↦ crossoverSourcePositiveStateTrace q.1 q.2
  let p : X[k] → M[k] × X[k] := fun x ↦ (T,x)
  have hf : Continuous f := @continuous_crossoverSourcePositiveStateTrace_joint k
  have hp : Continuous p := continuous_const.prodMk continuous_id
  change Continuous (f ∘ p)
  exact hf.comp hp

def crossoverSourcePositiveContinuumCost {k : ℕ} (T : M[k]) (x : X[k]) : ℝ :=
  (crossoverSourcePathIntegral (crossoverSourcePositiveStateTrace T x)).re

theorem continuous_crossoverSourcePositiveContinuumCost {k : ℕ} (T : M[k]) :
    Continuous (crossoverSourcePositiveContinuumCost T) :=
  Complex.continuous_re.comp (continuous_crossoverSourcePathIntegral.comp (continuous_crossoverSourcePositiveStateTrace T))

theorem continuous_crossoverSourcePositiveContinuumCost_joint {k : ℕ} :
    Continuous (fun p : M[k] × X[k] ↦ crossoverSourcePositiveContinuumCost p.1 p.2) :=
  Complex.continuous_re.comp
    (continuous_crossoverSourcePathIntegral.comp continuous_crossoverSourcePositiveStateTrace_joint)

theorem crossoverSourcePositiveContinuumCost_nonneg {k : ℕ} (T : M[k]) (x : X[k]) :
    0 ≤ crossoverSourcePositiveContinuumCost T x := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  let f := crossoverSourcePositiveStateTrace T x
  let F := crossoverSourcePositiveStateGram x
  have hF (t : unitInterval) : (F t).PosDef := crossoverSourcePositiveStateGram_posDef x t
  unfold crossoverSourcePositiveContinuumCost crossoverSourcePathIntegral
  change 0 ≤ Complex.reCLM (∫ s in (0:ℝ)..1, f (p s))
  have hI : IntervalIntegrable (fun s : ℝ ↦ f (p s)) volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u _
  change 0 ≤ (Tᴴ*F (p u)*T*(F (p u))⁻¹).trace.re
  exact (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre _ _
    ((hF (p u)).posSemidef.conjTranspose_mul_mul_same T) (hF (p u)).inv.posSemidef)).1

def crossoverSourcePositiveContinuumWeight {k : ℕ} (T : M[k]) : BoundedContinuousFunction X[k] ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (Real.exp (-crossoverSourcePositiveContinuumCost T x):ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_crossoverSourcePositiveContinuumCost T).neg))
    1 (fun x ↦ by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (crossoverSourcePositiveContinuumCost_nonneg T x))

end NHBandPoisson
