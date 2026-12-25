module

public import NHBandPoisson.CrossoverRankOneExactRadialWinding
public import NHBandPoisson.CrossoverRankOneNormalBorderCalibration

/-! Restoring the Gaussian factor and the common radial constant
recovers the finite-width scalar action and the exact radial product. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverRankOneOrdinaryRadialProduct {L : ℕ} (k : ℕ) (q : ℝ) (y : Fin L → ℝ) : ℂ :=
  ∏ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) (q:ℂ)
    (crossoverRankOneAngularFactor (y ((finRotate L).symm i)) (y i))

theorem crossoverRankOneMixedScalarLikelihood_mul_gaussian_eq_radials {L : ℕ}
    (k : ℕ) (q q' : ℝ) (b y : Fin L → ℝ) :
    let W := (k+1:ℝ)
    let Z := Complex.exp (((-W*(quadraticRingEnergy q b+quadraticRingEnergy q' y)):ℝ):ℂ)
    let U := crossoverRankOneRadialCommonFactor k q'^L
    U*Z*Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
      crossoverRankOneAngularScalarCorrection q' W y)*crossoverRankOneRegularRadialRatio k q' y =
      (Real.exp (-W*periodicEnergy q b):ℂ)*crossoverRankOneOrdinaryRadialProduct k q' y := by
  intro W Z U
  let e := (finRotate L).symm
  let T (i : Fin L) := crossoverRankOneAngularFactor (y (e i)) (y i)
  let A := ∑ i, crossoverRankOneAngularLogWeight W q' (T i)
  let E := periodicEnergy q b
  let Q := quadraticRingEnergy q b+quadraticRingEnergy q' y
  have hP : crossoverRankOnePositiveScalarCorrection q W b=
      -W*(E-quadraticRingEnergy q b) := by
    unfold crossoverRankOnePositiveScalarCorrection E
    rw [Finset.sum_sub_distrib,sum_crossoverScalarFrameStepEnergy,sum_crossoverScalarActionQuadratic]
  have hA : crossoverRankOneAngularScalarCorrection q' W y=A+(W*quadraticRingEnergy q' y:ℝ) := by
    unfold crossoverRankOneAngularScalarCorrection A
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Complex.ofReal_sum,sum_crossoverScalarActionQuadratic]
    push_cast
    rfl
  have hZ : Z*Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
      crossoverRankOneAngularScalarCorrection q' W y) =
      Complex.exp (A+((-W*E:ℝ):ℂ)) := by
    unfold Z
    rw [← Complex.exp_add,hP,hA]
    congr 1
    push_cast
    ring
  have hC : crossoverRankOneRadialCommonFactor k q'≠0 := by
    apply norm_pos_iff.mp
    rw [norm_crossoverRankOneRadialCommonFactor]
    unfold crossoverRadialGammaConstant
    positivity
  have hU : U*Complex.exp A≠0 := mul_ne_zero (pow_ne_zero _ hC) (Complex.exp_ne_zero _)
  rw [mul_assoc U Z,hZ,Complex.exp_add,Complex.ofReal_exp]
  change U*(Complex.exp A*Complex.exp ((-W*E:ℝ):ℂ))*
    (crossoverRankOneOrdinaryRadialProduct k q' y/(U*Complex.exp A)) =
    Complex.exp ((-W*E:ℝ):ℂ)*crossoverRankOneOrdinaryRadialProduct k q' y
  calc
    _ = (Complex.exp ((-W*E:ℝ):ℂ)*crossoverRankOneOrdinaryRadialProduct k q' y)*
      ((U*Complex.exp A)/(U*Complex.exp A)) := by ring
    _ = _ := by rw [div_self hU,mul_one]

theorem crossoverRankOneScalarLikelihood_mul_gaussian_eq_radials {L : ℕ}
    (k : ℕ) (q : ℝ) (b y : Fin L → ℝ) :
    let W := (k+1:ℝ)
    let Z := Complex.exp (((-W*(quadraticRingEnergy q b+quadraticRingEnergy q y)):ℝ):ℂ)
    let U := crossoverRankOneRadialCommonFactor k q^L
    U*Z*Complex.exp ((crossoverRankOnePositiveScalarCorrection q W b:ℂ)+
      crossoverRankOneAngularScalarCorrection q W y)*crossoverRankOneRegularRadialRatio k q y =
      (Real.exp (-W*periodicEnergy q b):ℂ)*crossoverRankOneOrdinaryRadialProduct k q y :=
  crossoverRankOneMixedScalarLikelihood_mul_gaussian_eq_radials k q q b y

end NHBandPoisson
