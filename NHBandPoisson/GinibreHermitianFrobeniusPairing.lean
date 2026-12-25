module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.GinibreDeterminantTraceBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pairing Hermitian matrices by the trace gives the ordinary real
dot product in their Frobenius coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix F F ℂ

def ginibreHermitianFrobeniusReadout (A : M) : K → ℝ :=
  ginibreHermitianTangentComponent (hermitianMatrixReadout A)

theorem continuous_ginibreHermitianFrobeniusReadout : Continuous (ginibreHermitianFrobeniusReadout (k:=k)) := by
  apply continuous_pi
  rintro (i | p)
  · change Continuous (fun A : M ↦ (A i i).re)
    exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))
  · rcases p with p | p
    · change Continuous (fun A : M ↦ Real.sqrt 2*(A p.1 p.2.val).re)
      exact continuous_const.mul
        (Complex.continuous_re.comp ((continuous_apply p.2.val).comp (continuous_apply p.1)))
    · change Continuous (fun A : M ↦ Real.sqrt 2*(A p.1 p.2.val).im)
      exact continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply p.2.val).comp (continuous_apply p.1)))

private theorem ginibreHermitianTangentComponent_add (x y : X) (p : K) :
    ginibreHermitianTangentComponent (x+y) p =
      ginibreHermitianTangentComponent x p+ginibreHermitianTangentComponent y p := by
  rcases p with i | p
  · rfl
  · rcases p with p | p
    · change Real.sqrt 2*((x.2 p+y.2 p).re) = _
      rw [Complex.add_re,mul_add]
      rfl
    · change Real.sqrt 2*((x.2 p+y.2 p).im) = _
      rw [Complex.add_im,mul_add]
      rfl

theorem ginibreHermitianFrobeniusReadout_add (A B : M) (p : K) :
    ginibreHermitianFrobeniusReadout (A+B) p =
      ginibreHermitianFrobeniusReadout A p+ginibreHermitianFrobeniusReadout B p := by
  unfold ginibreHermitianFrobeniusReadout
  rw [hermitianMatrixReadout_add,ginibreHermitianTangentComponent_add]

theorem sum_ginibreHermitianFrobeniusReadout_sq {A : M} (hA : A.IsHermitian) :
    ∑ p : K, (ginibreHermitianFrobeniusReadout A p)^2 = (A*A).trace.re := by
  unfold ginibreHermitianFrobeniusReadout
  rw [← ginibreHermitianFrobeniusSq_eq_component,hermitianMatrixOfCoordinates_readout A hA,
    ginibreComplexFrobeniusSq_eq_trace_re,hA.eq]

theorem sum_ginibreHermitianFrobeniusReadout_mul {A B : M}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ p : K, ginibreHermitianFrobeniusReadout A p*ginibreHermitianFrobeniusReadout B p =
      (A*B).trace.re := by
  have h := sum_ginibreHermitianFrobeniusReadout_sq (hA.add hB)
  have hExpand : (∑ p : K, (ginibreHermitianFrobeniusReadout (A+B) p)^2) =
      (∑ p : K, (ginibreHermitianFrobeniusReadout A p)^2) +
        2*(∑ p : K, ginibreHermitianFrobeniusReadout A p*ginibreHermitianFrobeniusReadout B p) +
        ∑ p : K, (ginibreHermitianFrobeniusReadout B p)^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [ginibreHermitianFrobeniusReadout_add]
    ring
  rw [hExpand] at h
  rw [sum_ginibreHermitianFrobeniusReadout_sq hA,sum_ginibreHermitianFrobeniusReadout_sq hB] at h
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,Complex.add_re,Complex.add_re,Complex.add_re,Matrix.trace_mul_comm B A] at h
  linarith only [h]

theorem ginibreHermitian_trace_mul_eq_ofReal_re {A B : M}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A*B).trace.re:ℂ)=(A*B).trace := by
  have h := Matrix.trace_conjTranspose (A*B)
  rw [Matrix.conjTranspose_mul,hB.eq,hA.eq,Matrix.trace_mul_comm B A,Complex.star_def] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  have hi' : (A*B).trace.im=0 := by linarith only [hi]
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im,hi'])

theorem ginibreHermitianFrobeniusReadout_matrixOfComponents (x : K → ℝ) :
    ginibreHermitianFrobeniusReadout
      (hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents x)) = x := by
  unfold ginibreHermitianFrobeniusReadout
  rw [hermitianMatrixReadout_ofCoordinates]
  exact funext (ginibreHermitianTangentComponent_ofComponents x)

theorem ginibreHermitianMatrixOfComponents_readout {A : M} (hA : A.IsHermitian) :
    hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents
      (ginibreHermitianFrobeniusReadout A)) = A := by
  unfold ginibreHermitianFrobeniusReadout
  rw [ginibreHermitianTangentOfComponents_component,hermitianMatrixOfCoordinates_readout A hA]

end NHBandPoisson
