module

public import NHBandPoisson.CrossoverCenterPhysicalPositiveSkew
public import NHBandPoisson.CrossoverCenterPositiveLagCentering

/-! Any failure of additive closure of the positive triangular
field affects the pure center coefficient only through its skew mean. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)

def crossoverCenterMassSkewLinear (k : ℕ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℂ →ₗ[ℂ] Matrix (Fin (k+1)) (Fin (k+1)) ℂ where
  toFun A := Matrix.of fun i j ↦ if j < i then A i j else if i < j then -A i j else 0
  map_add' A B := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [not_lt_of_ge h.le,h,add_comm]
    · simp
    · simp [h]
  map_smul' a A := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [not_lt_of_ge h.le,h]
    · simp
    · simp [h]

theorem crossoverCenterSkewPart_ginibreFrameLinearPart (x : X) :
    crossoverCenterSkewPart (ginibreFrameLinearPart x)=
      crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates x) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [show (crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates x)) i j =
      if j < i then hermitianMatrixOfCoordinates x i j else
        if i < j then -hermitianMatrixOfCoordinates x i j else 0 from rfl,
      hermitianMatrixOfCoordinates_above x h]
    simp [crossoverCenterSkewPart,ginibreFrameLinearPart,ginibreFrameShear,Matrix.conjTranspose_apply,
      not_lt_of_ge h.le,h,h.ne]
  · simp [crossoverCenterSkewPart,ginibreFrameLinearPart,Matrix.conjTranspose_apply,crossoverCenterMassSkewLinear]
  · rw [show (crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates x)) i j =
      if j < i then hermitianMatrixOfCoordinates x i j else
        if i < j then -hermitianMatrixOfCoordinates x i j else 0 from rfl,
      hermitianMatrixOfCoordinates_below x h]
    simp [crossoverCenterSkewPart,ginibreFrameLinearPart,ginibreFrameShear,Matrix.conjTranspose_apply,
      not_lt_of_ge h.le,h,h.ne']

def crossoverCenterFrameFirstLinear (k : ℕ) :
    HermitianMatrixCoordinates (k+1) →ₗ[ℝ] Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  (1/2:ℝ) • ((LinearMap.id+crossoverCenterMassSkewLinear k).restrictScalars ℝ).comp
    (hermitianMatrixOfCoordinatesLinear (k+1))

theorem crossoverCenterFrameFirstLinear_apply (x : X) :
    crossoverCenterFrameFirstLinear k x=ginibreFrameLinearPart x := by
  change (1/2:ℝ) • (hermitianMatrixOfCoordinates x+crossoverCenterMassSkewLinear k
    (hermitianMatrixOfCoordinates x))=ginibreFrameLinearPart x
  rw [← crossoverCenterSkewPart_ginibreFrameLinearPart,← ginibreFrameLinearPart_add_conjTranspose]
  simp only [crossoverCenterSkewPart]
  rw [show ∀ A B : M,(A+B)+(A-B)=A+A by intros; abel]
  module

private theorem crossoverCenterPositiveSkewTraceLog_sub_centered (U : J→M) :
    let u := crossoverCenterPositiveMassMean U
    crossoverCenterPositiveSkewTraceLog U-crossoverCenterPositiveSkewTraceLog (fun i ↦ U i-u)=
      ((k+1:ℕ):ℂ)*((l+1:ℕ):ℂ)*(∑ h : J,crossoverCenterPositiveSkewTraceLogLag h)*(u^2).trace := by
  intro u
  have hMean : (∑ i : J,U i)=((l+1:ℕ):ℂ) • u :=
    sum_eq_length_smul_crossoverCenterPositiveMassMean U
  have hMeanShift (h : J) : (∑ i : J,U (i+h))=((l+1:ℕ):ℂ) • u :=
    (Equiv.sum_comp (Equiv.addRight h) U).trans hMean
  have h (h : J) : (∑ i : J,(U i*U (i+h)).trace)-
      (∑ i : J,((U i-u)*(U (i+h)-u)).trace)=((l+1:ℕ):ℂ)*(u^2).trace := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib,
      ← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,hMean,hMeanShift,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Matrix.smul_mul,Matrix.mul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ,Matrix.trace_smul,smul_eq_mul,pow_two]
    ring
  simp only [crossoverCenterPositiveSkewTraceLog,← mul_sub,← Finset.sum_sub_distrib,h,← Finset.sum_mul]
  ring

set_option maxHeartbeats 11000000 in
theorem crossoverCenterPhysicalPositiveCoefficient_eq_mass_add_skewMean
    (hl : 3≤l+1) (x : J→X) :
    let Y := hermitianMatrixOfCoordinates ∘ x
    let u := crossoverCenterMassSkewLinear k (crossoverCenterPositiveMassMean Y)
    crossoverCenterPhysicalPositiveCoefficient x=crossoverCenterHermitianPositiveLagCoefficient Y+
      ((k+1:ℕ):ℂ)*((l+1:ℕ):ℂ)*(∑ h : J,crossoverCenterPositiveSkewTraceLogLag h)*(u^2).trace := by
  intro Y u
  let U := crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ x
  let a : ℝ := (((l+1:ℕ):ℝ)⁻¹)
  let z : X := a • ∑ i : J,x i
  let y (i : J) := x i-z
  have hZ : (∑ i : J,y i)=0 := by
    simp only [y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      z,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,a]
    rw [mul_inv_cancel₀ (by positivity : ((l+1:ℕ):ℝ)≠0),one_smul,sub_self]
  have hY : (∑ i : J,ginibreFrameLinearPart (y i))=0 := by
    simp only [← crossoverCenterFrameFirstLinear_apply,← map_sum,hZ,map_zero]
  have hUY (i : J) : crossoverCenterSkewPart (ginibreFrameLinearPart (y i))=U i-u := by
    simp only [y,crossoverCenterSkewPart_ginibreFrameLinearPart,
      ← show ∀ v : X, hermitianMatrixOfCoordinatesLinear (k+1) v=hermitianMatrixOfCoordinates v from fun _ ↦ rfl,
      map_sub]
    change crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates (x i))-
      crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates z)=_
    have hU : crossoverCenterMassSkewLinear k (hermitianMatrixOfCoordinates (x i))=U i :=
      (crossoverCenterSkewPart_ginibreFrameLinearPart (x i)).symm
    have hM : hermitianMatrixOfCoordinates z=crossoverCenterPositiveMassMean Y := by
      change hermitianMatrixOfCoordinatesLinear (k+1) (a • ∑ j : J,x j)=_
      rw [map_smul,map_sum,crossoverCenterPositiveMassMean]
      change a • (∑ j : J,Y j)=_
      rw [← Complex.coe_smul]
      simp only [a,Complex.ofReal_inv,Complex.ofReal_natCast]
    rw [hU,hM]
  have hu : crossoverCenterPositiveMassMean U=u := by
    change _=crossoverCenterMassSkewLinear k (crossoverCenterPositiveMassMean Y)
    simp only [crossoverCenterPositiveMassMean,map_smul,map_sum, U,Y,Function.comp_apply,
      crossoverCenterSkewPart_ginibreFrameLinearPart]
  have hZero := crossoverCenterPositiveSkewTraceLog_of_closed hl y hY
  have hC : crossoverCenterPositiveSkewTraceLog (fun i ↦ U i-u)=0 := by
    rw [← show (crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ y)=(fun i ↦ U i-u) from funext hUY]
    exact hZero
  have hS := crossoverCenterPositiveSkewTraceLog_sub_centered U
  rw [hu] at hS
  change crossoverCenterPositiveSkewTraceLog U-crossoverCenterPositiveSkewTraceLog (fun i ↦ U i-u)=_ at hS
  rw [hC,sub_zero] at hS
  rw [crossoverCenterPhysicalPositiveCoefficient_eq_hermitian_add_skew x]
  change _=_+_
  rw [show (crossoverCenterSkewPart ∘ ginibreFrameLinearPart ∘ x)=U from rfl,hS]

end NHBandPoisson
