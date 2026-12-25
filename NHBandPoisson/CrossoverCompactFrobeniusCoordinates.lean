module

public import NHBandPoisson.GinibreAngularRealCoordinates
public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! Scaling the two off-diagonal real coordinates by one over
square root of two gives orthonormal Frobenius coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "V" => (F×F→ℝ)

def crossoverCompactFrobeniusWeight (p : F×F) : ℝ :=
  if p.1=p.2 then 1 else (Real.sqrt 2)⁻¹

def crossoverCompactFrobeniusCoordinates (k : ℕ) :
    (Fin k×Fin k→ℝ)→L[ℝ] Matrix (Fin k) (Fin k) ℂ :=
  (ginibreHermitianCoordinateMap k).comp
    ((LinearMap.pi fun p : Fin k×Fin k ↦
      crossoverCompactFrobeniusWeight p • LinearMap.proj p).toContinuousLinearMap)

theorem crossoverCompactFrobeniusCoordinates_apply (x : V) :
    crossoverCompactFrobeniusCoordinates k x =
      ginibreHermitianRealCoordinates (fun p ↦ crossoverCompactFrobeniusWeight p*x p) := by
  rw [← ginibreHermitianCoordinateMap_apply]
  rfl

theorem isHermitian_crossoverCompactFrobeniusCoordinates (x : V) :
    (crossoverCompactFrobeniusCoordinates k x).IsHermitian := by
  rw [crossoverCompactFrobeniusCoordinates_apply]
  exact isHermitian_ginibreHermitianRealCoordinates _

theorem normSq_crossoverCompactFrobeniusCoordinates_entry (x : V) (i j : F) :
    ‖crossoverCompactFrobeniusCoordinates k x i j‖^2=(x (i,j)^2+x (j,i)^2)/2 := by
  let y (p : F×F) := crossoverCompactFrobeniusWeight p*x p
  have hSame (i : F) : y (i,i)=x (i,i) := by simp [y,crossoverCompactFrobeniusWeight]
  have hOff {i j : F} (h : i≠j) : y (i,j)^2=(x (i,j))^2/2 := by
    dsimp only [y,crossoverCompactFrobeniusWeight]
    rw [ite_eq_right h,mul_pow,inv_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hU (a b : F) (h : a<b) : ‖ginibreHermitianRealCoordinates y a b‖^2=y (a,b)^2+y (b,a)^2 := by
    rw [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_above _ h,Complex.sq_norm]
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  rw [crossoverCompactFrobeniusCoordinates_apply]
  change ‖ginibreHermitianRealCoordinates y i j‖^2=_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hU i j h,hOff h.ne,hOff h.ne']
    ring
  · rw [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_diag,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    change y (i,i)^2=_
    rw [hSame]
    ring
  · have hH := isHermitian_ginibreHermitianRealCoordinates y
    have hConj : ginibreHermitianRealCoordinates y i j =
        star (ginibreHermitianRealCoordinates y j i) := by
      exact ((congrFun (congrFun hH.eq i) j)).symm
    rw [hConj,norm_star,hU j i h,hOff h.ne,hOff h.ne']
    ring

theorem ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates (x : V) :
    ginibreHilbertSchmidtSq (crossoverCompactFrobeniusCoordinates k x)=∑ p,x p^2 := by
  rw [ginibreHilbertSchmidtSq_eq_sum,Fintype.sum_prod_type]
  simp only [normSq_crossoverCompactFrobeniusCoordinates_entry,← Finset.sum_div,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : F ↦ x (j,i)^2)]
  ring

theorem trace_re_crossoverCompactFrobeniusCoordinates (x : V) :
    (crossoverCompactFrobeniusCoordinates k x).trace.re=∑ i,x (i,i) := by
  rw [crossoverCompactFrobeniusCoordinates_apply,Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diag,ginibreHermitianRealCoordinates,crossoverCompactFrobeniusWeight]

def crossoverCompactHermitianBasis (k : ℕ) (p : Fin k×Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  crossoverCompactFrobeniusCoordinates k (Pi.single p 1)

end NHBandPoisson
