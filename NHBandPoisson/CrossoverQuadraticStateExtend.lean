module

public import NHBandPoisson.CrossoverClosedTangentStatePath
public import NHBandPoisson.CrossoverClosedTangentShearReadout

/-! Appending the next log diagonal and conditioned shear gives the
enlarged state continuously, with resampling on the finite grid. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)
local notation "L[" k "]" => C(unitInterval,Fin k→ℝ)
local notation "X[" k "]" => L[k]×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

def crossoverAppendLogPath (k : ℕ) (p : L[k]×B) : L[k+1] :=
  ⟨fun t ↦ Fin.snoc (α:=fun _ ↦ ℝ) (p.1 t) (p.2 t),by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply i).comp p.1.continuous
    | last => simpa only [Fin.snoc_last] using p.2.continuous⟩

theorem continuous_crossoverAppendLogPath (k : ℕ) : Continuous (crossoverAppendLogPath k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | cast i =>
    change Continuous (fun q : (L[k]×B)×unitInterval ↦ Fin.snoc (α:=fun _ ↦ ℝ) (q.1.1 q.2) (q.1.2 q.2) i.castSucc)
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp (continuous_fst.fst.eval continuous_snd)
  | last =>
    change Continuous (fun q : (L[k]×B)×unitInterval ↦ Fin.snoc (α:=fun _ ↦ ℝ) (q.1.1 q.2) (q.1.2 q.2) (Fin.last k))
    simp only [Fin.snoc_last]
    exact continuous_fst.snd.eval continuous_snd

def crossoverQuadraticStateExtend (k : ℕ) (p : (X[k]×B)×V[k]) : X[k+1] :=
  (crossoverAppendLogPath k (p.1.1.1,p.1.2),
    crossoverTriangularExtendPath k (p.1.1.2,p.1.2,crossoverConjugateShearPath p.2))

theorem continuous_crossoverQuadraticStateExtend (k : ℕ) : Continuous (crossoverQuadraticStateExtend k) :=
  ((continuous_crossoverAppendLogPath k).comp (continuous_fst.fst.fst.prodMk continuous_fst.snd)).prodMk
    ((continuous_crossoverTriangularExtendPath k).comp (continuous_fst.fst.snd.prodMk
      (continuous_fst.snd.prodMk (continuous_crossoverConjugateShearPath.comp continuous_snd))))

set_option maxHeartbeats 5200000 in
theorem crossoverClosedTangentLogPath_succ (k l : ℕ) (x : U[k+1,l]) :
    let y := (ginibreTangentRowSplit k l x).1
    let A := ginibreTangentFrozenLeadingComponents y
    crossoverClosedTangentLogPath (k+1) l x=
      crossoverAppendLogPath k (crossoverClosedTangentLogPath k l A,crossoverClosedTangentLastLogPath k l x) := by
  intro y A
  apply ContinuousMap.ext
  intro t
  funext i
  have H (j : Fin (k+1)) : y (.inl j)=x (.inl j) := by
    have h := ginibreTangentRowSplit_read x (.inl j)
    simpa only [y,ginibreTangentRowIndexSplit_diag,Sum.elim_inl] using h
  change ringIncrementPathReadout (l+1) (1/2) (x (.inl i)) t=
    Fin.snoc (α:=fun _ ↦ ℝ) (fun j ↦ ringIncrementPathReadout (l+1) (1/2) (A (.inl j)) t)
      (ringIncrementPathReadout (l+1) (1/2) (y (.inl (Fin.last k))) t) i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last,H]
  | cast j =>
    rw [Fin.snoc_castSucc]
    change ringIncrementPathReadout (l+1) (1/2) (x (.inl j.castSucc)) t=
      ringIncrementPathReadout (l+1) (1/2) (y (.inl j.castSucc)) t
    rw [H]

set_option maxHeartbeats 6200000 in
theorem crossoverClosedTangentStatePath_succ_eq_resample (k l : ℕ) (x : U[k+1,l]) :
    let y := ginibreTangentRowSplit k l x
    let E := ginibreTangentFrozenClosingWeight y.1
    let η := ginibreTangentConjugateShearRow y.2
    let c := ginibreFrameRowMeanShift E η
    let z (i : Fin (l+1)) (b : Fin k) := star ((η i+c) b)
    let U₀ := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    let p := ((crossoverClosedTangentStatePath k l (ginibreTangentFrozenLeadingComponents y.1),
      crossoverClosedTangentLastLogPath k l x),U₀ (ginibreSiteComplexRealification z))
    let Q := crossoverQuadraticStateExtend k p
    crossoverClosedTangentStatePath (k+1) l x=(Q.1,crossoverPathResample l Q.2) := by
  intro y E η c z U₀ p Q
  refine Prod.ext (crossoverClosedTangentLogPath_succ k l x) ?_
  let A := ginibreTangentFrozenLeadingComponents y.1
  let b := crossoverClosedTangentLastLogPath k l x
  let s := crossoverConjugateShearPath (U₀ (ginibreSiteComplexRealification z))
  let V₀ := crossoverClosedTangentPrefixPath k l A
  have hS : crossoverClosedTangentLastShearPath k l x=crossoverPathResample l s :=
    crossoverClosedTangentLastShearPath_eq_resample k l x
  change crossoverClosedTangentPrefixPath (k+1) l x=crossoverPathResample l (crossoverTriangularExtendPath k (V₀,b,s))
  rw [crossoverClosedTangentPrefixPath_succ_eq_resample k l x]
  change crossoverPathResample l (crossoverTriangularExtendPath k (V₀,b,crossoverClosedTangentLastShearPath k l x))=
    crossoverPathResample l (crossoverTriangularExtendPath k (V₀,b,s))
  rw [hS]
  unfold crossoverPathResample
  congr 1
  funext i
  let t := crossoverGridEndpoint l i
  have hT : crossoverPathResample l s t=s t := crossoverLatticeInterpolatedPath_at_grid l _ i
  change (crossoverTriangularExtendPath k (V₀,b,crossoverPathResample l s)) t=
    (crossoverTriangularExtendPath k (V₀,b,s)) t
  let e : Fin k⊕Fin 1≃Fin (k+1) := finSumFinEquiv
  change Matrix.submatrix (crossoverTriangularRowMatrix k (V₀ t,b t,crossoverPathResample l s t)) e.symm e.symm=
    Matrix.submatrix (crossoverTriangularRowMatrix k (V₀ t,b t,s t)) e.symm e.symm
  rw [hT]

end NHBandPoisson
