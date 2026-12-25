module

public import NHBandPoisson.CrossoverClosedTangentPathAssembly
public import NHBandPoisson.CrossoverTriangularWeightPath
public import NHBandPoisson.GinibreFrameFreeDiagonalPrefix

/-! The joint log-diagonal and triangular prefix readout determines the
next weighted shear exactly at each site. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverClosedTangentLogPath (k l : ℕ) (x : U[k,l]) : C(unitInterval,Fin k→ℝ) :=
  ⟨fun t b ↦ ringIncrementPathReadout (l+1) (1/2) (x (.inl b)) t,
    continuous_pi fun b ↦ (ringIncrementPathReadout (l+1) (1/2) (x (.inl b))).continuous⟩

def crossoverClosedTangentStatePath (k l : ℕ) (x : U[k,l]) : X[k] :=
  (crossoverClosedTangentLogPath k l x,crossoverClosedTangentPrefixPath k l x)

theorem crossoverClosedTangentLogPath_at_grid (k l : ℕ) (x : U[k,l]) (i : Fin (l+1)) (b : Fin k) :
    crossoverClosedTangentLogPath k l x (crossoverGridEndpoint l i.castSucc) b=
      ginibreFrameFreeDiagonalPrefix (ginibreFrameTangentFreeCoordinates x) b i := by
  have ht : crossoverGridEndpoint l i.castSucc=quadraticRingSiteTime i := by
    apply Subtype.ext
    change (i.val:ℝ)/(l+1:ℝ)=(i.val:ℝ)/((l+1:ℕ):ℝ)
    rw [Nat.cast_succ]
  change ringIncrementPathReadout (l+1) (1/2) (x (.inl b)) (crossoverGridEndpoint l i.castSucc)=_
  rw [ht,ringIncrementPathReadout_at_site,ginibreFrameFreeDiagonalPrefix_eq_prefixBonds,
    ginibreFrameAdditiveCloseCoordinates_tangent]
  change (1/2)*(∑ j∈prefixBonds i,(x (.inl b)).val j)=∑ j∈prefixBonds i,(x (.inl b)).val j/2
  rw [← Finset.sum_div]
  ring

set_option maxHeartbeats 5200000 in
theorem ginibreFrameActualTangentPrefix_lower_and_diag (k l : ℕ) (x : U[k,l]) (i : Fin (l+1)) :
    (ginibreFrameActualTangentPrefix x i).val.IsLowerTriangular ∧
      ∀ b,(ginibreFrameActualTangentPrefix x i).val b b=(Real.exp
        (ginibreFrameFreeDiagonalPrefix (ginibreFrameTangentFreeCoordinates x) b i):ℂ) := by
  let a := ginibreFrameTangentFreeCoordinates x
  let y := (ginibreFrameSuccessiveClosure l k a).1
  let B (j : Fin (l+1)) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates y j)
  let d (j : Fin (l+1)) (b : Fin k) := (ginibreFrameCloseCoordinates y j).1 b/2
  obtain ⟨hT,hD⟩ := ginibreLowerTriangular_ordered_prod (ginibreFramePrefix B i) (ginibreFramePrefix d i)
    (fun _ ↦ ginibreFrameTriangular_lower _) (fun _ _ ↦ ginibreFrameTriangular_diag _ _)
  refine ⟨hT,fun b ↦ ?_⟩
  change ((List.ofFn (ginibreFramePrefix B i)).prod).val b b=_
  rw [hD]
  have hPrefix : (∑ j,ginibreFramePrefix d i j b)=ginibreFrameFreeDiagonalPrefix y b i := by
    unfold ginibreFrameFreeDiagonalPrefix
    apply Finset.sum_congr rfl
    intro j _
    let t : Fin l := ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
    change (ginibreFrameCloseCoordinates y t.castSucc).1 b/2=(y t).1 b/2
    rw [ginibreFrameCloseCoordinates,Fin.snoc_castSucc]
  rw [hPrefix,ginibreFrameFreeDiagonalPrefix_successiveClosure]

theorem crossoverPositiveShearPathWeight_closedTangentState_at_grid
    (k l : ℕ) (x : U[k,l]) (i : Fin (l+1)) :
    crossoverPositiveShearPathWeight k (crossoverClosedTangentStatePath k l x,crossoverGridEndpoint l i.castSucc)=
      (ginibreFrameActualTangentPrefix x i).val := by
  obtain ⟨hT,hD⟩ := ginibreFrameActualTangentPrefix_lower_and_diag k l x i
  ext a b
  unfold crossoverPositiveShearPathWeight
  split_ifs with hLt hEq
  · exact (hT hLt).symm
  · subst b
    change (Real.exp (crossoverClosedTangentLogPath k l x (crossoverGridEndpoint l i.castSucc) a):ℂ)=_
    rw [crossoverClosedTangentLogPath_at_grid,hD]
  · exact congrFun (congrFun (crossoverClosedTangentPrefixPath_at_grid k l x i) a) b

set_option maxHeartbeats 6200000 in
theorem crossoverTriangularShearWeight_frozen_at_grid (k l : ℕ) (x : U[k+1,l]) (i : Fin (l+1)) :
    let y := (ginibreTangentRowSplit k l x).1
    let p := (crossoverClosedTangentStatePath k l (ginibreTangentFrozenLeadingComponents y),
      crossoverClosedTangentLastLogPath k l x)
    crossoverTriangularShearWeight k (p,crossoverGridEndpoint l i.castSucc)=ginibreTangentFrozenClosingWeight y i := by
  intro y p
  let a (j : Fin l) := ginibreTangentFrozenDiagonal y j.castSucc
  let B := ginibreTangentFrozenLeadingComponents y
  let t := crossoverGridEndpoint l i.castSucc
  have hLog : p.2 t=∑ j,ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j :=
    crossoverClosedTangentLastLogPath_at_grid k l x i
  change (Real.exp (p.2 t):ℂ) • (crossoverPositiveShearPathWeight k
    (crossoverClosedTangentStatePath k l B,t))⁻¹=ginibreTangentFrozenClosingWeight y i
  rw [hLog,crossoverPositiveShearPathWeight_closedTangentState_at_grid,← Matrix.coe_units_inv]
  rfl

theorem crossoverClosedTangentLogPath_one (k l : ℕ) (x : U[k,l]) :
    crossoverClosedTangentLogPath k l x 1=0 := by
  funext i
  exact ringIncrementPathReadout_one (1/2) (x (.inl i))

theorem crossoverClosedTangentLastLogPath_one (k l : ℕ) (x : U[k+1,l]) :
    crossoverClosedTangentLastLogPath k l x 1=0 :=
  ringIncrementPathReadout_one _ _

theorem crossoverGridEndpoint_last_eq_one (l : ℕ) : crossoverGridEndpoint l (Fin.last (l+1))=1 := by
  apply Subtype.ext
  change ((l+1:ℕ):ℝ)/(l+1:ℝ)=1
  rw [Nat.cast_succ,div_self (by positivity)]

set_option maxHeartbeats 6500000 in
theorem crossoverPositiveShearFrozenPaths_eq_resample
    (k l : ℕ) (x : U[k+1,l]) :
    let y := (ginibreTangentRowSplit k l x).1
    let p := (crossoverClosedTangentStatePath k l (ginibreTangentFrozenLeadingComponents y),
      crossoverClosedTangentLastLogPath k l x)
    let S := crossoverTriangularShearWeightPath k p
    crossoverPositiveShearFrozenPaths k l y=(crossoverPathResample l S.1,crossoverPathResample l S.2) := by
  intro y p S
  have hAtEnd : crossoverTriangularShearWeight k (p,1)=1 := by
    have hB : p.2 1=0 := crossoverClosedTangentLastLogPath_one k l x
    have hL : p.1.1 1=0 := crossoverClosedTangentLogPath_one k l _
    have hP : p.1.2 1=(1:Matrix (Fin k) (Fin k) ℂ) := by
      rw [← crossoverGridEndpoint_last_eq_one l]
      exact crossoverClosedTangentPrefixPath_at_last k l _
    have hG : crossoverPositiveShearPathWeight k (p.1,1)=1 := by
      ext i j
      unfold crossoverPositiveShearPathWeight
      split_ifs with hij heq
      · exact (Matrix.one_apply_ne (α:=ℂ) hij.ne).symm
      · subst j
        rw [hL]
        simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.one_apply_eq]
      · exact congrFun (congrFun hP i) j
    unfold crossoverTriangularShearWeight
    rw [hB,Real.exp_zero,Complex.ofReal_one,hG,inv_one,one_smul]
  have hLog (i : Fin (l+1)) (j : Fin k) :
      Real.log ((ginibreTangentFrozenClosingWeight y i j j).re)=S.1 (crossoverGridEndpoint l i.castSucc) j := by
    let t := crossoverGridEndpoint l i.castSucc
    have hEq := (crossoverTriangularShearWeight_lower_and_diag k (p,t)).2 j
    rw [crossoverTriangularShearWeight_frozen_at_grid k l x i] at hEq
    change _=p.2 t-p.1.1 t j
    rw [hEq,Complex.ofReal_re,Real.log_exp]
  have hFirst : Fin.snoc (α:=fun _ ↦ Fin k→ℝ)
      (fun i j ↦ Real.log ((ginibreTangentFrozenClosingWeight y i j j).re)) (fun _ ↦ 0)=
      fun i ↦ S.1 (crossoverGridEndpoint l i) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,crossoverGridEndpoint_last_eq_one]
      funext j
      change 0=p.2 1-p.1.1 1 j
      rw [show p.2 1=0 from crossoverClosedTangentLastLogPath_one k l x,
        show p.1.1 1=0 from crossoverClosedTangentLogPath_one k l _]
      simp
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact funext (hLog i)
  have hSecond : Fin.snoc (α:=fun _ ↦ Fin k→Fin k→ℂ)
      (fun i a b ↦ ginibreTangentFrozenClosingWeight y i a b) (fun a b ↦ (1:Matrix (Fin k) (Fin k) ℂ) a b)=
      fun i ↦ S.2 (crossoverGridEndpoint l i) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last,crossoverGridEndpoint_last_eq_one]
      exact hAtEnd.symm
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (crossoverTriangularShearWeight_frozen_at_grid k l x i).symm
  unfold crossoverPositiveShearFrozenPaths crossoverPathResample
  dsimp only
  rw [hFirst,hSecond]

end NHBandPoisson
