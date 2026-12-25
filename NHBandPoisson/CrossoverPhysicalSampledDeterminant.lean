module

public import NHBandPoisson.CrossoverPhysicalTensorPaths
public import NHBandPoisson.CrossoverBalancedPathDeterminant

/-! The matrix path mesh gives the exact balanced causal determinant of
the physical positive-frame and closed angular height samples. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped Kronecker Matrix.Norms.L2Operator Topology ComplexOrder MatrixOrder BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "d" => Fintype.card N
local notation "Γ" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "State" => C(unitInterval,Fin k→ℝ)×Γ
local notation "Path" => C(unitInterval,EuclideanSpace ℂ P)
local notation "X" => (GinibreHermitianComponent k→RingIncrements (l+1))
local notation "proj" => Set.projIcc (0:ℝ) 1 zero_le_one

theorem continuous_crossoverPhysicalStateGram (l : ℕ) :
    Continuous (crossoverPhysicalStateGram (k:=k) l) := by
  let gram := crossoverQuadraticGramPath k
  have hP := continuous_crossoverQuadraticGramPath k
  let A (x : State) : {a : M // 0≤a}×Γ :=
    (⟨crossoverSourceGridGramAverage l (gram x),
      (crossoverSourceGridGramAverage_posDef l (gram x) (crossoverQuadraticGramPath_posDef k x)).posSemidef.nonneg⟩,gram x)
  have hMean : Continuous (crossoverSourceGridGramAverage l : Γ→M) := by
    let v (i : Fin (l+1)) (p : Γ) : M := p (crossoverGridEndpoint l i.castSucc)
    have hv (i : Fin (l+1)) : Continuous (v i) := continuous_eval_const (crossoverGridEndpoint l i.castSucc)
    have hs : Continuous (fun p : Γ ↦ ∑ i : Fin (l+1),v i p) :=
      continuous_finsetSum Finset.univ (fun i _ ↦ hv i)
    exact hs.const_smul (((l+1:ℕ):ℝ)⁻¹)
  have hA : Continuous A := ((hMean.comp hP).subtype_mk _).prodMk hP
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuousAt_crossoverSourceGramCongruencePath (A x)
    (crossoverSourceGridGramAverage_posDef l (gram x) (crossoverQuadraticGramPath_posDef k x))).comp
    (f:=A) hA.continuousAt

theorem crossoverPhysicalStateGram_at_grid (x : X) (i : J) :
    (crossoverPhysicalStateGram l (crossoverClosedTangentStatePath k l x)).val
      (crossoverGridEndpoint l i.castSucc)=
      ginibreFrameSiteMass (ginibreFramePhysicalPrefix x) i :=
  crossoverSourceGramCongruencePath_closedState_at_grid x i

theorem crossoverPhysicalTensorWeights_at_grid (x : X) (a₀ : G) (y : J→G) (i : J) :
    let H₀ := ginibreFramePhysicalPrefix x
    let g := ginibreFrameSiteMass H₀ i
    let u := ginibreClosedHeightReadout a₀ y i
    let p := (crossoverPhysicalStateGram l (crossoverClosedTangentStatePath k l x)).val
    let t := crossoverGridEndpoint l i.castSucc
    crossoverPhysicalTensorWeights a₀ p (crossoverCompactBridgeInterpolatedPath l y) t=
      (crossoverPositiveTensor g u,crossoverInverseTensor g u) := by
  intro H₀ g u p t
  unfold crossoverPhysicalTensorWeights crossoverPositiveTensor crossoverInverseTensor
  rw [show p t=g from crossoverPhysicalStateGram_at_grid x i,
      show a₀.val*crossoverCompactAngularMatrix (crossoverCompactBridgeInterpolatedPath l y t)=u.val
        from crossoverCompactAngularMatrix_at_grid a₀ y i]

set_option maxHeartbeats 2400000 in
theorem crossoverPhysicalSampledDeterminant_eq_causal
    (x : X) (a₀ : G) (u : J→G) (Z : H) (c : ℂ) :
    let F₀ := ginibreFrameSiteMass (ginibreFramePhysicalPrefix x)
    let U := ginibreClosedHeightReadout a₀ u
    let P₀ (i : J) := crossoverPositiveTensor (F₀ i) (U i)
    let Q₀ (i : J) := crossoverInverseTensor (F₀ i) (U i)
    let p := crossoverPhysicalStateGram l (crossoverClosedTangentStatePath k l x)
    let y := crossoverCompactBridgeInterpolatedPath l u
    let E := crossoverPhysicalTensorPaths a₀ Z c p y
    crossoverBlockEulerSampledDeterminant l E.1 E.2=
      (Matrix.fromBlocks
        (1+crossoverBalancedCausalKernel Z P₀ Q₀ (((1/(l+1):ℝ):ℂ)*c))
        (crossoverBalancedCutColumns (L:=l+1) (k:=k))
        (crossoverBalancedCutReadout P₀ Q₀ ((1/(l+1):ℝ):ℂ)) (0:Matrix N N ℂ)).det := by
  intro F₀ U P₀ Q₀ p y E
  rw [det_crossoverBalancedCausalBorder_eq_euler,crossoverBlockEulerSampledDeterminant]
  apply det_crossoverBlockEulerBorder_congr
  · intro j hj
    let i : J := ⟨j,hj⟩
    let e := (Fintype.equivFin N).symm
    have ht : proj (crossoverArcMeshTime l j)=crossoverGridEndpoint l i.castSucc := by
      rw [projIcc_of_mem zero_le_one (crossoverArcMeshTime_mem l hj.le)]
      apply Subtype.ext
      rfl
    have h := crossoverPhysicalTensorWeights_at_grid x a₀ u i
    unfold crossoverBalancedCausalStep
    rw [dite_eq_left hj,ht]
    change (1/(l+1):ℝ) •
      (Matrix.fromBlocks (0:H)
        (-(c • (Z*(crossoverPhysicalTensorWeights a₀ p.val y (crossoverGridEndpoint l i.castSucc)).2)))
        (-(c • (Zᴴ*(crossoverPhysicalTensorWeights a₀ p.val y (crossoverGridEndpoint l i.castSucc)).1))) 0).submatrix e e=_
    rw [h]
    change (((1/(l+1):ℝ):ℂ) •
      (Matrix.fromBlocks (0:H) (-(c • (Z*Q₀ i))) (-(c • (Zᴴ*P₀ i))) (0:H))).submatrix e e=_
    simp only [Matrix.fromBlocks_smul,smul_zero,smul_neg,smul_smul]
    rfl
  · intro j hj
    let i : J := ⟨j,hj⟩
    let e := (Fintype.equivFin N).symm
    have ht : proj (crossoverArcMeshTime l j)=crossoverGridEndpoint l i.castSucc := by
      rw [projIcc_of_mem zero_le_one (crossoverArcMeshTime_mem l hj.le)]
      apply Subtype.ext
      rfl
    have h := crossoverPhysicalTensorWeights_at_grid x a₀ u i
    unfold crossoverBalancedCausalWeight
    rw [dite_eq_left hj,ht]
    change (((1/(l+1):ℝ):ℂ) • Matrix.fromBlocks
      (crossoverPhysicalTensorWeights a₀ p.val y (crossoverGridEndpoint l i.castSucc)).1 0 0
      (crossoverPhysicalTensorWeights a₀ p.val y (crossoverGridEndpoint l i.castSucc)).2).submatrix e e=_
    rw [h,Matrix.fromBlocks_smul,smul_zero]

end NHBandPoisson
