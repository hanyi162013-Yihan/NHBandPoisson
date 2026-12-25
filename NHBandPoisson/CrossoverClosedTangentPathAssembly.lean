module

public import NHBandPoisson.CrossoverTriangularPathAssembly
public import NHBandPoisson.GinibreFrameActualPrefix
public import NHBandPoisson.GinibreFramePrefixShearBounds
public import NHBandPoisson.RingIncrementPathCell

/-! The lattice closed frame is assembled from the preceding prefix,
the new additive log bridge and the new weighted shear bridge. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,Fin k→ℂ)

def crossoverClosedTangentNodes (k l : ℕ) (x : U[k,l]) : Fin (l+2)→Fin k→Fin k→ℂ :=
  Fin.snoc (α:=fun _ ↦ Fin k→Fin k→ℂ)
    (fun i a b ↦ (ginibreFrameActualTangentPrefix x i).val a b) (fun a b ↦ (1:M[k]) a b)

def crossoverClosedTangentPrefixPath (k l : ℕ) (x : U[k,l]) : P[k] :=
  crossoverLatticeInterpolatedPath l (crossoverClosedTangentNodes k l x)

def crossoverClosedTangentLastLogPath (k l : ℕ) (x : U[k+1,l]) : C(unitInterval,ℝ) :=
  ringIncrementPathReadout (l+1) (1/2) ((ginibreTangentRowSplit k l x).1 (.inl (Fin.last k)))

def crossoverClosedTangentLastShearPath (k l : ℕ) (x : U[k+1,l]) : V[k] :=
  let y := ginibreTangentRowSplit k l x
  let E := ginibreTangentFrozenClosingWeight y.1
  let η := ginibreTangentConjugateShearRow y.2
  let c := ginibreFrameRowMeanShift E η
  crossoverLatticeInterpolatedPath l (Fin.snoc (α:=fun _ ↦ Fin k→ℂ)
    (fun i ↦ ∑ j,ginibreFramePrefix (fun t ↦ (η t+c) ᵥ* E t) i j) 0)

theorem crossoverClosedTangentPrefixPath_at_grid (k l : ℕ) (x : U[k,l]) (i : Fin (l+1)) :
    crossoverClosedTangentPrefixPath k l x (crossoverGridEndpoint l i.castSucc)=
      (ginibreFrameActualTangentPrefix x i).val := by
  unfold crossoverClosedTangentPrefixPath crossoverClosedTangentNodes
  rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→Fin k→ℂ),Fin.snoc_castSucc]

theorem crossoverClosedTangentPrefixPath_at_last (k l : ℕ) (x : U[k,l]) :
    crossoverClosedTangentPrefixPath k l x (crossoverGridEndpoint l (Fin.last (l+1)))=(1:M[k]) := by
  unfold crossoverClosedTangentPrefixPath crossoverClosedTangentNodes
  rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→Fin k→ℂ),Fin.snoc_last]

set_option maxHeartbeats 4700000 in
theorem crossoverClosedTangentLastLogPath_at_grid (k l : ℕ) (x : U[k+1,l]) (i : Fin (l+1)) :
    let y := (ginibreTangentRowSplit k l x).1
    let a (j : Fin l) := ginibreTangentFrozenDiagonal y j.castSucc
    crossoverClosedTangentLastLogPath k l x (crossoverGridEndpoint l i.castSucc)=
      ∑ j,ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j := by
  intro y a
  let r := y (.inl (Fin.last k))
  let f (j : Fin (l+1)) := (r.val j)/2
  have h (j : Fin i.val) :
      ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j=ginibreFramePrefix f i j := by
    let t : Fin l := ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)⟩
    change ginibreFrameClosingRowLogDiagonal a t.castSucc=f t.castSucc
    unfold ginibreFrameClosingRowLogDiagonal
    rw [Fin.snoc_castSucc]
    rfl
  have ht : crossoverGridEndpoint l i.castSucc=quadraticRingSiteTime i := by
    apply Subtype.ext
    change (i.val:ℝ)/(l+1:ℝ)=(i.val:ℝ)/((l+1:ℕ):ℝ)
    rw [Nat.cast_succ]
  change ringIncrementPathReadout (l+1) (1/2) r (crossoverGridEndpoint l i.castSucc)=_
  rw [ht,ringIncrementPathReadout_at_site]
  simp_rw [h]
  rw [sum_ginibreFramePrefix_eq_sum_prefixBonds]
  change (1/2)*(∑ t∈prefixBonds i,r.val t)=∑ t∈prefixBonds i,r.val t/2
  rw [← Finset.sum_div]
  ring

set_option maxHeartbeats 6300000 in
theorem crossoverClosedTangentPrefixPath_succ_eq_resample (k l : ℕ) (x : U[k+1,l]) :
    let y := (ginibreTangentRowSplit k l x).1
    let v := crossoverClosedTangentPrefixPath k l (ginibreTangentFrozenLeadingComponents y)
    let b := crossoverClosedTangentLastLogPath k l x
    let s := crossoverClosedTangentLastShearPath k l x
    crossoverClosedTangentPrefixPath (k+1) l x=
      crossoverPathResample l (crossoverTriangularExtendPath k (v,b,s)) := by
  intro y v b s
  let e : (Fin k⊕Fin 1)≃Fin (k+1) := finSumFinEquiv
  have hinj : Function.Injective (fun A : M[k+1] ↦ A.submatrix e e) := by
    intro A B h
    ext i j
    have he := congrArg (fun C : Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) ℂ ↦ C (e.symm i) (e.symm j)) h
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using he
  unfold crossoverClosedTangentPrefixPath crossoverClosedTangentNodes at ⊢
  unfold crossoverPathResample
  congr 1
  funext i
  apply hinj
  induction i using Fin.lastCases with
  | last =>
    let t := crossoverGridEndpoint l (Fin.last (l+1))
    have hT : t=1 := by
      apply Subtype.ext
      change ((l+1:ℕ):ℝ)/(l+1:ℝ)=1
      rw [Nat.cast_succ,div_self (by positivity)]
    have hv : v t=(1:M[k]ˣ).val := by
      change crossoverClosedTangentPrefixPath k l (ginibreTangentFrozenLeadingComponents y)
        (crossoverGridEndpoint l (Fin.last (l+1)))=(1:M[k])
      exact crossoverClosedTangentPrefixPath_at_last k l _
    have hb : b t=0 := hT.symm ▸ ringIncrementPathReadout_one (1/2) _
    have hs : s t=0 := by
      unfold s crossoverClosedTangentLastShearPath t
      rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→ℂ),Fin.snoc_last]
    rw [Fin.snoc_last]
    change (1:M[k+1]).submatrix e e=Matrix.submatrix (crossoverTriangularExtendPath k (v,b,s) t) e e
    rw [Matrix.submatrix_one_equiv,crossoverTriangularExtendPath_submatrix k (v,b,s) t 1 hv]
    change (1:Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) ℂ)=ginibreFrameRow 1 (b t) (s t)
    rw [hb,hs,ginibreFrameRow_one]
  | cast i =>
    let t := crossoverGridEndpoint l i.castSucc
    let H := ginibreFrameActualTangentPrefix (ginibreTangentFrozenLeadingComponents y) i
    have hv : v t=H.val := crossoverClosedTangentPrefixPath_at_grid k l _ i
    rw [Fin.snoc_castSucc]
    change (ginibreFrameActualTangentPrefix x i).val.submatrix e e=
      Matrix.submatrix (crossoverTriangularExtendPath k (v,b,s) t) e e
    rw [crossoverTriangularExtendPath_submatrix k (v,b,s) t H hv]
    have hb := crossoverClosedTangentLastLogPath_at_grid k l x i
    dsimp only at hb
    have hs : s t=(∑ j,ginibreFramePrefix (fun t ↦
        (ginibreTangentConjugateShearRow (ginibreTangentRowSplit k l x).2 t+
          ginibreFrameRowMeanShift (ginibreTangentFrozenClosingWeight y)
            (ginibreTangentConjugateShearRow (ginibreTangentRowSplit k l x).2)) ᵥ*
              ginibreTangentFrozenClosingWeight y t) i j) := by
      unfold s crossoverClosedTangentLastShearPath t
      rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→ℂ),Fin.snoc_castSucc]
    change (ginibreFrameActualTangentPrefix x i).val.submatrix e e=ginibreFrameRow H (b t) (s t)
    rw [show b t=_ from hb,hs]
    exact ginibreFrameActualTangentPrefix_eq_row x i

end NHBandPoisson
