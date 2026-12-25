module

public import NHBandPoisson.CrossoverClosedTangentStatePath
public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.GinibreFrameTangentFreeEquiv
public import NHBandPoisson.GinibreFrameSuccessiveClosureEquiv

/-! The closing-weight sample consists of the preceding additive frame
and one additional independent additive log diagonal. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "I[" l "]" => RingIncrements (l+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→I[l]
local notation "Y[" k "," l "]" => Fin l→HermitianMatrixCoordinates k
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→I[l]

def ginibreFrameQuadraticReadoutEquiv (k l : ℕ) : U[k,l] ≃ᵐ Y[k,l] :=
  (ginibreFrameTangentFreeEquiv k l).trans (ginibreFrameSuccessiveClosureEquiv l k)

theorem measurePreserving_ginibreFrameQuadraticReadoutEquiv {k l : ℕ}
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
    MeasurePreserving (ginibreFrameQuadraticReadoutEquiv (k+1) l) (ginibreFrameQuadraticTangentMeasure k l q W)
      ((ginibreFrameHierarchicalLaw l q W hK (k+1)).withDensity (ginibreFrameHierarchicalDensity l q W (k+1))) := by
  intro hK
  refine ⟨(ginibreFrameQuadraticReadoutEquiv (k+1) l).measurable,?_⟩
  exact map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical hq hδ hδ' hBulk hW

def crossoverFrozenOfLeadingAndDiagonal (k l : ℕ) (p : U[k,l]×I[l]) : F[k,l] :=
  Sum.elim (Fin.lastCases p.2 (fun j ↦ p.1 (.inl j))) (fun j ↦ p.1 (.inr j))

theorem measurable_crossoverFrozenOfLeadingAndDiagonal (k l : ℕ) :
    Measurable (crossoverFrozenOfLeadingAndDiagonal k l) := by
  apply measurable_pi_iff.mpr
  intro i
  rcases i with j|j
  · induction j using Fin.lastCases with
    | last => simpa only [crossoverFrozenOfLeadingAndDiagonal,Sum.elim_inl,Fin.lastCases_last] using
        (measurable_snd : Measurable (Prod.snd : U[k,l]×I[l]→I[l]))
    | cast j =>
      simp only [crossoverFrozenOfLeadingAndDiagonal,Sum.elim_inl,Fin.lastCases_castSucc]
      have hj : Measurable (fun x : U[k,l] ↦ x (.inl j)) := measurable_pi_apply _
      exact hj.comp measurable_fst
  · exact (measurable_pi_apply (Sum.inr j : GinibreHermitianComponent k)).comp measurable_fst

theorem ginibreTangentFrozenLeadingComponents_of_leading_and_diagonal
    (k l : ℕ) (p : U[k,l]×I[l]) :
    ginibreTangentFrozenLeadingComponents (crossoverFrozenOfLeadingAndDiagonal k l p)=p.1 := by
  funext i
  rcases i with i|i
  · simp only [ginibreTangentFrozenLeadingComponents,ginibreTangentFrozenLeadingEmbedding,
      crossoverFrozenOfLeadingAndDiagonal,Function.Embedding.coeFn_mk,Sum.map_inl,Sum.elim_inl,Fin.lastCases_castSucc]
  · rfl

theorem crossoverFrozenOfLeadingAndDiagonal_last (k l : ℕ) (p : U[k,l]×I[l]) :
    crossoverFrozenOfLeadingAndDiagonal k l p (.inl (Fin.last k))=p.2 := by
  simp only [crossoverFrozenOfLeadingAndDiagonal,Sum.elim_inl,Fin.lastCases_last]

theorem crossoverPositiveShearFrozenPaths_of_leading_and_diagonal (k l : ℕ) (p : U[k,l]×I[l]) :
    let v := crossoverClosedTangentStatePath k l p.1
    let b := ringIncrementPathReadout (l+1) (1/2) p.2
    let S := crossoverTriangularShearWeightPath k (v,b)
    crossoverPositiveShearFrozenPaths k l (crossoverFrozenOfLeadingAndDiagonal k l p)=
      (crossoverPathResample l S.1,crossoverPathResample l S.2) := by
  intro v b S
  let f := crossoverFrozenOfLeadingAndDiagonal k l p
  let e := ginibreTangentRowSplit k l
  let x := e.symm (f,0)
  have hX : e x=(f,0) := e.apply_symm_apply _
  have hF : (ginibreTangentRowSplit k l x).1=f := congrArg Prod.fst hX
  have hLead : ginibreTangentFrozenLeadingComponents f=p.1 :=
    ginibreTangentFrozenLeadingComponents_of_leading_and_diagonal k l p
  have hB : crossoverClosedTangentLastLogPath k l x=b := by
    unfold crossoverClosedTangentLastLogPath b
    rw [hF]
    exact congrArg (ringIncrementPathReadout (l+1) (1/2)) (crossoverFrozenOfLeadingAndDiagonal_last k l p)
  have h := crossoverPositiveShearFrozenPaths_eq_resample k l x
  dsimp only at h
  rwa [hF,hLead,hB] at h

theorem measurable_crossoverClosedTangentStatePath (k l : ℕ) :
    Measurable (crossoverClosedTangentStatePath k l) := by
  have hLog : Continuous (crossoverClosedTangentLogPath k l) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    have hE : Continuous (fun x : U[k,l] ↦ x (.inl i)) := continuous_apply _
    have hT : Continuous (fun x : U[k,l]×unitInterval ↦ x.1 (.inl i)) := hE.comp continuous_fst
    exact ((continuous_ringIncrementPathReadout (l+1) (1/2)).comp hT).eval continuous_snd
  have hNodes : Measurable (crossoverClosedTangentNodes k l) := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.lastCases with
    | last =>
      simpa only [crossoverClosedTangentNodes,Fin.snoc_last] using
        (measurable_const : Measurable (fun _ : U[k,l] ↦ fun a b ↦ (1:Matrix (Fin k) (Fin k) ℂ) a b))
    | cast i =>
      simp only [crossoverClosedTangentNodes,Fin.snoc_castSucc]
      exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
        (measurable_ginibreFrameActualTangentPrefix_val i).eval_matrix
  have hPrefix : Measurable (crossoverClosedTangentPrefixPath k l) :=
    (continuous_crossoverLatticeInterpolatedPath (E:=Fin k→Fin k→ℂ) l).measurable.comp hNodes
  exact hLog.measurable.prodMk hPrefix

end NHBandPoisson
