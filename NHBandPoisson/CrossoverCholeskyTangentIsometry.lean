module

public import NHBandPoisson.CrossoverCholeskyMetric
public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import NHBandPoisson.GinibreSummedAngularLog

/-! The lower-triangular representative of a Hermitian tangent
vector gives orthonormal coordinates for the pulled-back cone metric. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => (Fin k×Fin k→ℝ)

def crossoverCholeskyTangentFromHermitian (k : ℕ) (Y : M[k]) : M[k] :=
  fun i j ↦ if j < i then Y i j else if i=j then (Y i i)/2 else 0

theorem crossoverCholeskyTangentFromHermitian_add_conjTranspose {k : ℕ}
    (Y : M[k]) (hY : Y.IsHermitian) :
    crossoverCholeskyTangentFromHermitian k Y+(crossoverCholeskyTangentFromHermitian k Y)ᴴ=Y := by
  let X := crossoverCholeskyTangentFromHermitian k Y
  ext i j
  change X i j+star (X j i)=Y i j
  have hEntry : star (Y j i)=Y i j := congrArg (fun A : M[k] ↦ A i j) hY.eq
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [X,crossoverCholeskyTangentFromHermitian,ite_eq_right hij.not_gt,ite_eq_right hij.ne,
      ite_eq_left hij,zero_add,hEntry]
  · simp only [X,crossoverCholeskyTangentFromHermitian,lt_irrefl,ite_false,ite_true,
      star_div₀,star_ofNat,hEntry]
    ring
  · simp only [X,crossoverCholeskyTangentFromHermitian,ite_eq_left hji,ite_eq_right hji.not_gt,
      ite_eq_right hji.ne,star_zero,add_zero]

theorem trace_crossoverCholeskyFrobeniusTangent_pullback {k : ℕ}
    (H : M[k]) (hH : IsUnit H.det) (x : R[k]) :
    let Y := crossoverCompactFrobeniusCoordinates k x
    let X := crossoverCholeskyTangentFromHermitian k Y
    let P := H*Hᴴ
    let V := H*(X+Xᴴ)*Hᴴ
    trace ((P⁻¹*V)*(P⁻¹*V))=(∑ i,x i^2:ℝ) := by
  intro Y X P V
  have hY : Y.IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates x
  have hX : X+Xᴴ=Y := crossoverCholeskyTangentFromHermitian_add_conjTranspose Y hY
  rw [show trace ((P⁻¹*V)*(P⁻¹*V))=trace ((X+Xᴴ)*(X+Xᴴ)) from
      trace_crossoverCholeskyMetric_pullback H X hH,hX,← pow_two,
    trace_pow_two_ginibreHermitian_eq_hilbertSchmidt Y hY]
  congr 1
  exact ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates x

end NHBandPoisson
