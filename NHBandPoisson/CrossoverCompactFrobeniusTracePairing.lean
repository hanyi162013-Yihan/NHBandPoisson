module

public import NHBandPoisson.CrossoverCompactFrobeniusConjugation

/-! Polarization of the squared Frobenius norm gives the trace
pairing and the corresponding Parseval identity on Hermitian matrices. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => J[k]→ℝ

theorem trace_re_crossoverCompactFrobeniusCoordinates_mul {k : ℕ} (x y : V[k]) :
    ((crossoverCompactFrobeniusCoordinates k x)*(crossoverCompactFrobeniusCoordinates k y)).trace.re
      = ∑ p,x p*y p := by
  let P := crossoverCompactFrobeniusCoordinates k
  have hSq (z : V[k]) : ((P z)^2).trace.re=∑ p,(z p)^2 := by
    have hH := isHermitian_crossoverCompactFrobeniusCoordinates z
    have h := ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates z
    change ((P z)ᴴ * P z).trace.re=_ at h
    rw [hH.eq,← pow_two] at h
    exact h
  have hTrace : (((P x+P y)^2).trace).re=
      ((P x)^2).trace.re+2*(P x*P y).trace.re+((P y)^2).trace.re := by
    have hM : (P x+P y)^2=(P x)^2+P x*P y+P y*P x+(P y)^2 := by noncomm_ring
    rw [hM]
    simp only [Matrix.trace_add,Complex.add_re,Matrix.trace_mul_comm (P y) (P x)]
    ring
  rw [← map_add,hSq,hSq,hSq] at hTrace
  have hExpand : (∑ p,((x+y) p)^2)=(∑ p,(x p)^2)+2*(∑ p,x p*y p)+(∑ p,(y p)^2) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Pi.add_apply]
    ring
  rw [hExpand] at hTrace
  change (P x*P y).trace.re=_
  linarith

theorem trace_re_crossoverCompactHermitianBasis_mul {k : ℕ} (A : M[k]) (hA : A.IsHermitian) (p : J[k]) :
    ((crossoverCompactHermitianBasis k p)*A).trace.re=crossoverCompactFrobeniusReadout k A p := by
  let x := crossoverCompactFrobeniusReadout k A
  have h := trace_re_crossoverCompactFrobeniusCoordinates_mul (Pi.single p 1) x
  rw [crossoverCompactFrobeniusCoordinates_readout k A hA] at h
  simpa [crossoverCompactHermitianBasis,Pi.single_apply] using h

theorem sum_sq_trace_re_crossoverCompactHermitianBasis_mul {k : ℕ} (A : M[k]) (hA : A.IsHermitian) :
    (∑ p,(((crossoverCompactHermitianBasis k p)*A).trace.re)^2)=ginibreHilbertSchmidtSq A := by
  simp_rw [trace_re_crossoverCompactHermitianBasis_mul A hA]
  conv_rhs =>
    rw [← crossoverCompactFrobeniusCoordinates_readout k A hA,
      ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
end NHBandPoisson
