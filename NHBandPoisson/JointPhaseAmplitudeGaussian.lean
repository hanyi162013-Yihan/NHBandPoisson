module

public import NHBandPoisson.JointPhaseMixedNormal
public import NHBandPoisson.JointPathAmplitudeNorm
public import NHBandPoisson.ComplexKernelGaussianShift
public import NHBandPoisson.ComplexKernelProjection

/-! The amplitude coordinates form a Gaussian kernel with one free
coordinate for each bond. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

abbrev PathPhaseAmplitudeEntry (n : ℕ) :=
  {p : Fin (n+1) × Fin (n+1) // OpenAdjacent p.1 p.2}

def pathPhaseAmplitudeValues (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    PathPhaseAmplitudeEntry n → ℂ := fun p ↦ A p.val.1 p.val.2

def pathPhaseAssembleAmplitude (a : PathPhaseAmplitudeEntry n → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ if h : OpenAdjacent i j then a ⟨(i,j),h⟩ else 0

theorem pathPhaseAssembleAmplitude_values (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : ∀ i j, ¬OpenAdjacent i j → A i j=0) :
    pathPhaseAssembleAmplitude (pathPhaseAmplitudeValues A)=A := by
  ext i j
  by_cases h : OpenAdjacent i j <;> simp [pathPhaseAssembleAmplitude,pathPhaseAmplitudeValues,h,hA i j]

theorem continuous_pathPhaseAssembleAmplitude :
    Continuous (pathPhaseAssembleAmplitude (n:=n)) := by
  apply continuous_matrix
  intro i j
  by_cases h : OpenAdjacent i j
  · simpa [pathPhaseAssembleAmplitude,h] using
      (continuous_apply (⟨(i,j),h⟩:PathPhaseAmplitudeEntry n) (A := fun _ ↦ ℂ))
  · simp only [pathPhaseAssembleAmplitude,Matrix.of_apply,dite_eq_right h]
    exact continuous_const

noncomputable def pathPhaseAmplitudeBasis (u t : Fin (n+1) → ℝ) :
    Matrix (PathPhaseAmplitudeEntry n) (Fin n) ℂ :=
  Matrix.of fun p e ↦ pathNormalizedAmplitudeEdge u t e p.val.1 p.val.2

theorem pathAmplitudeExpansion_supported (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ)
    (i j : Fin (n+1)) (h : ¬OpenAdjacent i j) :
    pathAmplitudeExpansion u t y i j=0 := by
  simp [pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,pathNormalizedAmplitudeEdge_supported _ _ _ _ _ h]

theorem pathPhaseAmplitudeBasis_mulVec (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ) :
    pathPhaseAmplitudeBasis u t*ᵥy=pathPhaseAmplitudeValues (pathAmplitudeExpansion u t y) := by
  funext p
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,pathPhaseAmplitudeBasis,Matrix.of_apply,
    pathPhaseAmplitudeValues,pathAmplitudeExpansion,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem pathPhaseAssembleAmplitude_mulVec_basis (u t : Fin (n+1) → ℝ) (y : Fin n → ℂ) :
    pathPhaseAssembleAmplitude (pathPhaseAmplitudeBasis u t*ᵥy)=pathAmplitudeExpansion u t y := by
  rw [pathPhaseAmplitudeBasis_mulVec,pathPhaseAssembleAmplitude_values _ (pathAmplitudeExpansion_supported u t y)]

theorem pathPhaseAmplitudeBasis_mulVec_injective (u t : Fin (n+1) → ℝ)
    (hu : ∀ i,0<u i) (ht : ∀ i,0<t i) : Function.Injective (pathPhaseAmplitudeBasis u t).mulVec := by
  intro x y h
  let T := pathPhaseAmplitudeBasis u t
  have hZ : T*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr h
  have hA : pathAmplitudeExpansion u t (x-y)=0 := by
    rw [← pathPhaseAssembleAmplitude_mulVec_basis,hZ]
    exact pathPhaseAssembleAmplitude_values 0 (fun _ _ _ ↦ rfl)
  have hN := sum_sq_norm_pathAmplitudeExpansion_offDiag u t hu ht (x-y)
  rw [hA] at hN
  simp only [Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),ite_self,Finset.sum_const_zero] at hN
  apply sub_eq_zero.mp
  exact (directionLengthSq_eq_zero_iff (x-y)).mp hN.symm

theorem pathPhaseAmplitudeBasis_gram_det_ne_zero (u t : Fin (n+1) → ℝ)
    (hu : ∀ i,0<u i) (ht : ∀ i,0<t i) :
    ((pathPhaseAmplitudeBasis u t)ᴴ*pathPhaseAmplitudeBasis u t).det≠0 := by
  have hPD := Matrix.PosDef.conjTranspose_mul_self _ (pathPhaseAmplitudeBasis_mulVec_injective u t hu ht)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)

theorem directionLengthSq_pathPhaseAmplitudeValues (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : ∀ i j, ¬OpenAdjacent i j → A i j=0) :
    directionLengthSq (pathPhaseAmplitudeValues A)=∑ i,∑ j,‖A i j‖^2 := by
  rw [← Fintype.sum_prod_type (fun p : Fin (n+1) × Fin (n+1) ↦ ‖A p.1 p.2‖^2)]
  calc
    _=∑ p : Fin (n+1) × Fin (n+1), if OpenAdjacent p.1 p.2 then ‖A p.1 p.2‖^2 else 0 := by
      unfold directionLengthSq pathPhaseAmplitudeValues
      rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun p : Fin (n+1) × Fin (n+1) ↦ OpenAdjacent p.1 p.2)
        (fun p ↦ ‖A p.1 p.2‖^2)
    _=_ := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : OpenAdjacent p.1 p.2 <;> simp [h,hA p.1 p.2]

theorem pathPhaseAmplitudeValues_eq_orthogonal_projection (u t : Fin (n+1) → ℝ)
    (hu : ∀ i,0<u i) (ht : ∀ i,0<t i)
    (x : PathPhaseAmplitudeEntry n → ℂ) (y : Fin n → ℂ)
    (hOrth : ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
      (∀ i j,¬OpenAdjacent i j → A i j=0) →
      A*ᵥpathPhaseAlignedAmplitude t=0 → pathPhaseAlignedAmplitude u ᵥ*A=0 →
      (∑ p : PathPhaseAmplitudeEntry n,conj (A p.val.1 p.val.2)*
        (x-pathPhaseAmplitudeValues (pathAmplitudeExpansion u t y)) p)=0) :
    kernelCoordinateProjection (pathPhaseAmplitudeBasis u t)*ᵥx=
      pathPhaseAmplitudeValues (pathAmplitudeExpansion u t y) := by
  let T := pathPhaseAmplitudeBasis u t
  apply kernelCoordinateProjection_mulVec_eq_of_constraints T (pathPhaseAmplitudeBasis_gram_det_ne_zero u t hu ht) x
  · exact ⟨y,pathPhaseAmplitudeBasis_mulVec u t y⟩
  · funext e
    rw [Matrix.mulVec_apply,dotProduct,Pi.zero_apply]
    exact hOrth (pathNormalizedAmplitudeEdge u t e) (fun i j ↦ pathNormalizedAmplitudeEdge_supported u t e i j)
      (pathNormalizedAmplitudeEdge_mulVec u t ht e) (vecMul_pathNormalizedAmplitudeEdge u t hu e)

end NHBandPoisson
