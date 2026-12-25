module

public import NHBandPoisson.CrossoverCenterSourceWeight
public import NHBandPoisson.CrossoverSourceCompactWindingTest

/-! The phase-compensating bounded path test converts the continuum
source and winding factors into their absolute value on unitary loops. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator BoundedContinuousFunction

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "P" => C(unitInterval,EuclideanSpace ℂ (F×F))
local notation "X" => (C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ))

theorem continuous_crossoverCenterAngularContinuumAction_anchor (d : F→ℂ) :
    Continuous (fun z : G×P ↦ crossoverCenterAngularContinuumAction z.1 d z.2) := by
  let H (z : G×P) := crossoverCenterAngularOrbitalTrace z.1 d z.2
  have hH : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let V (z : (G×P)×unitInterval) := z.1.1.val*crossoverCompactAngularMatrix (z.1.2 z.2)
    have hV : Continuous V := (continuous_subtype_val.comp continuous_fst.fst).matrix_mul
      (continuous_crossoverCompactAngularMatrix.comp (continuous_fst.snd.eval continuous_snd))
    let D := Matrix.diagonal d
    change Continuous (fun z ↦ ((V z)ᴴ*D*V z*Dᴴ).trace)
    exact (((hV.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hV).matrix_mul
      continuous_const).matrix_trace
  exact continuous_crossoverSourcePathIntegral.comp hH

def crossoverCenterSourcePhase (d : F→ℂ) (z : G×P) : ℂ :=
  Complex.exp (-Complex.I*((crossoverCenterAngularContinuumAction z.1 d z.2).im:ℂ))

theorem continuous_crossoverCenterSourcePhase (d : F→ℂ) :
    Continuous (crossoverCenterSourcePhase d) := by
  have hi := Complex.continuous_ofReal.comp (Complex.continuous_im.comp
    (continuous_crossoverCenterAngularContinuumAction_anchor d))
  exact Complex.continuous_exp.comp (hi.const_mul (-Complex.I))

theorem norm_crossoverCenterSourcePhase (d : F→ℂ) (z : G×P) :
    ‖crossoverCenterSourcePhase d z‖ = 1 := by
  unfold crossoverCenterSourcePhase
  rw [Complex.norm_exp]
  simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_self,neg_zero,Real.exp_zero]

def crossoverCenterSourcePhaseCompensator (a : G) (d : F→ℂ) : P→ᵇℂ :=
  crossoverSourceCompactWindingSignTest (k+1) (k+1) *
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : P ↦ crossoverCenterSourcePhase d (a,p))
      ((continuous_crossoverCenterSourcePhase d).comp (continuous_const.prodMk continuous_id))
      1 (fun p ↦ (norm_crossoverCenterSourcePhase d (a,p)).le)

theorem norm_crossoverCenterSourcePhaseCompensator_le (a : G) (d : F→ℂ) :
    ‖crossoverCenterSourcePhaseCompensator a d‖≤1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro p
  change ‖crossoverSourceCompactWindingSignTest (k+1) (k+1) p *
    Complex.exp (-Complex.I*((crossoverCenterAngularContinuumAction a d p).im:ℂ))‖≤1
  rw [norm_mul,Complex.norm_exp]
  simp only [neg_mul,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_self,neg_zero,Real.exp_zero,mul_one]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_crossoverSourceCompactWindingSignTest_le _ _)

theorem continuous_crossoverCenterSourcePhaseCompensator (d : F→ℂ) :
    Continuous (fun z : G×P ↦ crossoverCenterSourcePhaseCompensator z.1 d z.2) := by
  change Continuous (fun z : G×P ↦ crossoverSourceCompactWindingSignTest (k+1) (k+1) z.2 *
    crossoverCenterSourcePhase d z)
  exact ((crossoverSourceCompactWindingSignTest _ _).continuous.comp continuous_snd).mul
    (continuous_crossoverCenterSourcePhase d)

theorem crossoverCenterSourcePhaseCompensator_mul_source_on_loop
    (a : G) (d : F→ℂ) (A : M) (x : X) (p : CrossoverSourceCompactBasedLoop (k+1)) :
    crossoverSourceCompactWindingSignTest (k+1) (k+1) p.val *
      (crossoverCenterSourcePhaseCompensator a d p.val *
        crossoverCenterSourceContinuumWeight a d A (x,p.val)) =
      (‖crossoverCenterSourceContinuumWeight a d A (x,p.val)‖:ℂ) := by
  let u := crossoverCenterAngularContinuumAction a d p.val
  let v := crossoverSourcePositiveContinuumCost A x
  let w := crossoverSourceCompactWindingSignTest (k+1) (k+1) p.val
  have hw : w*w=1 := by
    unfold w
    rw [crossoverSourceCompactWindingSignTest_apply]
    let m := ((k+1:ℕ):ℤ)*crossoverSourceCompactDeterminantWinding p
    change (-1:ℂ)^m*(-1:ℂ)^m=1
    rw [← mul_zpow,neg_mul_neg,one_mul,_root_.one_zpow]
  have hExp : -Complex.I*(u.im:ℂ)+(u-(v:ℂ))=((u.re-v:ℝ):ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re,neg_mul,Complex.neg_re,Complex.mul_re,Complex.I_re,
        Complex.ofReal_im,Complex.ofReal_re,Complex.sub_re,zero_mul,mul_zero,sub_self,neg_zero,zero_add]
    · simp only [Complex.add_im,neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,zero_mul,one_mul,zero_add,sub_zero,neg_add_cancel]
  change w*(w*Complex.exp (-Complex.I*(u.im:ℂ))*Complex.exp (u-(v:ℂ))) =
    (‖Complex.exp (u-(v:ℂ))‖:ℂ)
  rw [show w*(w*Complex.exp (-Complex.I*(u.im:ℂ))*Complex.exp (u-(v:ℂ))) =
    (w*w)*(Complex.exp (-Complex.I*(u.im:ℂ))*Complex.exp (u-(v:ℂ))) by ring,
    hw,one_mul,← Complex.exp_add,hExp,Complex.norm_exp,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_exp]

end NHBandPoisson
