module

public import NHBandPoisson.GinibreQuadraticFormCoupling
public import NHBandPoisson.GinibreRankOneFullHaarPalmDisintegration

/-! The Hermitian quadratic form is a continuous function of the
rank-one projector and so is a physical eigenline mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def ginibreEigenlineHermitianForm (A P : BandMatrix W L) : ℝ :=
  (A*P).trace.re

theorem continuous_ginibreEigenlineHermitianForm (A : BandMatrix W L) :
    Continuous (ginibreEigenlineHermitianForm A) :=
  Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace

theorem ginibreEigenlineHermitianForm_lineProjector (A : BandMatrix W L) (v : BandVector W L) :
    ginibreEigenlineHermitianForm A (lineProjector v)=ginibreHermitianForm A (WithLp.toLp 2 v) := by
  rw [ginibreEigenlineHermitianForm,ginibreHermitianForm_toLp,lineProjector,Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec,dotProduct_comm]
  rfl

theorem ginibreEigenlineHermitianForm_fromBlockDirections (A : BandMatrix W L)
    (a : ℂ) (m : Fin L→ℝ) (u : Fin L→Fin W→ℂ) :
    ginibreEigenlineHermitianForm A (ginibreEigenlineFromBlockDirections ((a,m),u)).2=
      ginibreHermitianForm A (ginibreVectorOfBlockMass m u) := by
  change ginibreEigenlineHermitianForm A (lineProjector (ginibreVectorOfBlockMass m u).ofLp)=_
  rw [ginibreEigenlineHermitianForm_lineProjector]

end NHBandPoisson
