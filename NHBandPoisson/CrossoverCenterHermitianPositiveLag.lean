module

public import NHBandPoisson.CrossoverCenterPositiveTraceLog
public import NHBandPoisson.CrossoverCenterHermitianPositiveTraceLog

/-! The positive Hermitian edge Hessian is a scalar lag kernel
acting on the trace pairings of the mass field. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "K" => ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P)

def crossoverFrameFrobeniusReadout (x : X) (p : F×F) : ℝ :=
  if h : p.1 < p.2 then Real.sqrt 2*(x.2 ⟨p.1,p.2,h⟩).re else
    if h' : p.2 < p.1 then Real.sqrt 2*(x.2 ⟨p.2,p.1,h'⟩).im else x.1 p.1

set_option maxHeartbeats 8500000 in
theorem crossoverCompactFrobeniusCoordinates_frameReadout (x : X) :
    crossoverCompactFrobeniusCoordinates (k+1) (crossoverFrameFrobeniusReadout x) =
      hermitianMatrixOfCoordinates x := by
  rw [crossoverCompactFrobeniusCoordinates_apply,ginibreHermitianRealCoordinates]
  congr 1
  apply Prod.ext
  · funext i
    simp [crossoverFrameFrobeniusReadout,crossoverCompactFrobeniusWeight]
  · funext p
    have h : p.1 < p.2.val := p.2.property
    have h₂ : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [crossoverFrameFrobeniusReadout,crossoverCompactFrobeniusWeight,h,h.ne,h.ne',
      not_lt_of_ge h.le,ite_false,dite_eq_left,inv_mul_cancel_left₀ h₂]
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]

def crossoverCenterHermitianPositiveLagCoefficient (Y : J→M) : ℂ :=
  ((k+1:ℕ):ℂ)*∑ h : J, crossoverCenterPositiveTraceLogLag h * ∑ i : J,(Y i*Y (i+h)).trace

set_option maxHeartbeats 10000000 in
theorem crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius_eq_lag
    (b : F×F→J→ℝ) :
    let Y (i : J) := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
    crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • Y i))
      (crossoverCenterSpatialCovariancePerturbation
        (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i))) =
      crossoverCenterHermitianPositiveLagCoefficient Y := by
  intro Y
  have h := crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius b
  change crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • Y i))
      (crossoverCenterSpatialCovariancePerturbation
        (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i)))=_ at h
  rw [h,crossoverCenterHermitianPositiveLagCoefficient]
  conv_lhs =>
    arg 2
    arg 2
    intro p
    rw [crossoverEdgeTraceLogCoefficient_center_positive_scalar_eq_lag (b p)]
  congr 1
  simp only [Y,trace_crossoverCompactFrobeniusCoordinates_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₁ _
  rw [← Finset.mul_sum,Finset.sum_comm]

theorem crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frame_eq_lag (x : J→X) :
    let Y i := hermitianMatrixOfCoordinates (x i)
    crossoverEdgeTraceLogCoefficient K (crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • Y i))
      (crossoverCenterSpatialCovariancePerturbation
        (fun i ↦ crossoverCenterHermitianPositiveLocalQuadratic (Y (prev i)) (Y i))) =
      crossoverCenterHermitianPositiveLagCoefficient Y := by
  simpa only [crossoverCompactFrobeniusCoordinates_frameReadout] using
    crossoverEdgeTraceLogCoefficient_center_hermitian_positive_frobenius_eq_lag
      (fun p i ↦ crossoverFrameFrobeniusReadout (x i) p)

end NHBandPoisson
