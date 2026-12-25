module

public import NHBandPoisson.CrossoverCholeskyTangentIsometry
public import NHBandPoisson.CrossoverCompactHeatCoordinateVolume

/-! The volume factor at the identity is the determinant of the
linear map from raw Cholesky tangent coordinates to orthonormal
Hermitian coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => (Fin k×Fin k)
local notation "V[" k "]" => (I[k]→ℝ)

def crossoverCholeskyTangentWeight {k : ℕ} (p : I[k]) : ℝ :=
  (if p.1=p.2 then 2 else 1) * (crossoverCompactFrobeniusWeight p)⁻¹

def crossoverCholeskyTangentCoordinateMap (k : ℕ) (x : V[k]) : V[k] :=
  fun p ↦ crossoverCholeskyTangentWeight p*x p

def crossoverCholeskyRawTangent (k : ℕ) (x : V[k]) : Matrix (Fin k) (Fin k) ℂ :=
  crossoverCholeskyTangentFromHermitian k
    (ginibreHermitianCoordinateMap k (fun p ↦ (if p.1=p.2 then 2 else 1)*x p))

theorem crossoverCholeskyRawTangent_add_conjTranspose (k : ℕ) (x : V[k]) :
    crossoverCholeskyRawTangent k x+(crossoverCholeskyRawTangent k x)ᴴ=
      crossoverCompactFrobeniusCoordinates k (crossoverCholeskyTangentCoordinateMap k x) := by
  unfold crossoverCholeskyRawTangent
  rw [crossoverCholeskyTangentFromHermitian_add_conjTranspose,
    crossoverCompactFrobeniusCoordinates_apply,ginibreHermitianCoordinateMap_apply]
  · congr 1
    funext p
    unfold crossoverCholeskyTangentCoordinateMap crossoverCholeskyTangentWeight
    have h : crossoverCompactFrobeniusWeight p≠0 := by
      unfold crossoverCompactFrobeniusWeight
      split_ifs <;> positivity
    field_simp
  · rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _

theorem prod_crossoverCholeskyTangentWeight (k : ℕ) :
    (∏ p : I[k],crossoverCholeskyTangentWeight p)=(2:ℝ)^(k+ginibreTriangularDimension k) := by
  let e : Fin k ↪ I[k] := ⟨fun i ↦ (i,i),fun _ _ h ↦ congrArg Prod.fst h⟩
  have h : (Finset.univ : Finset I[k]).filter (fun p ↦ p.1=p.2)=(Finset.univ : Finset (Fin k)).map e := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      exact ⟨i,by change (i,i)=(i,j);rw [h]⟩
    · rintro ⟨i,h⟩
      exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
  unfold crossoverCholeskyTangentWeight
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,prod_crossoverCompactFrobeniusWeight,
    inv_inv,card_ginibreFlagLowerEntry,Finset.prod_ite,Finset.prod_const_one,mul_one,
    Finset.prod_const,h,Finset.card_map,Finset.card_univ,Fintype.card_fin,pow_add]

theorem det_crossoverCholeskyTangentCoordinateMap (k : ℕ) :
    (Matrix.diagonal (crossoverCholeskyTangentWeight (k:=k))).det=
      (2:ℝ)^(k+ginibreTriangularDimension k) := by
  rw [Matrix.det_diagonal,prod_crossoverCholeskyTangentWeight]

theorem map_crossoverCholeskyTangentCoordinateMap_volume (k : ℕ) :
    (volume:Measure V[k]).map (crossoverCholeskyTangentCoordinateMap k)=
      ENNReal.ofReal ((2:ℝ)^(k+ginibreTriangularDimension k))⁻¹ • volume := by
  let A := Matrix.diagonal (crossoverCholeskyTangentWeight (k:=k))
  have hA : 0<A.det := by unfold A; rw [det_crossoverCholeskyTangentCoordinateMap]; positivity
  have hMap : crossoverCholeskyTangentCoordinateMap k=Matrix.toLin' A := by
    funext x p
    change crossoverCholeskyTangentWeight p*x p=(A*ᵥx) p
    exact (Matrix.mulVec_diagonal _ _ _).symm
  rw [hMap,Real.map_matrix_volume_pi_eq_smul_volume_pi hA.ne',
    abs_of_nonneg (inv_nonneg.mpr hA.le)]
  unfold A
  rw [det_crossoverCholeskyTangentCoordinateMap]

end NHBandPoisson
