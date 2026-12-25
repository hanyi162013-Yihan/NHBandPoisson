module

public import NHBandPoisson.CrossoverClosedTangentPathAssembly
public import NHBandPoisson.CrossoverShearPathReadout
public import NHBandPoisson.GinibreFrameShiftMomentDisintegration

/-! The last shear coordinate of the closed tangent path is the
conjugate readout of the real Gaussian prefix on the lattice. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem crossoverClosedTangentLastShearPath_eq_resample (k l : ℕ)
    (x : GinibreHermitianComponent (k+1)→RingIncrements (l+1)) :
    let y := ginibreTangentRowSplit k l x
    let E := ginibreTangentFrozenClosingWeight y.1
    let η := ginibreTangentConjugateShearRow y.2
    let c := ginibreFrameRowMeanShift E η
    let z (i : Fin (l+1)) (b : Fin k) := star ((η i+c) b)
    let U := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (E i)ᴴ)
    crossoverClosedTangentLastShearPath k l x=
      crossoverPathResample l (crossoverConjugateShearPath (U (ginibreSiteComplexRealification z))) := by
  intro y E η c z U
  let v (i : Fin (l+1)) := (η i+c) ᵥ* E i
  have hStar (i : Fin (l+1)) : star ((E i)ᴴ *ᵥ z i)=v i := by
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
    have h : star (z i)=η i+c := by
      funext b
      exact star_star _
    rw [h]
  have hClose : (∑ i,v i)=0 := ginibreFrameRowMeanShift_closes E η
    (isUnit_det_sum_ginibreTangentFrozenClosingWeight y.1)
  unfold crossoverClosedTangentLastShearPath crossoverPathResample
  dsimp only
  congr 1
  funext j
  change Fin.snoc (α:=fun _ ↦ Fin k→ℂ) (fun i ↦ ∑ b,ginibreFramePrefix v i b) 0 j=
    crossoverConjugateShearPath (U (ginibreSiteComplexRealification z)) (crossoverGridEndpoint l j)
  rw [crossoverConjugateShearPath_site_at_grid]
  have hSum : star (∑ i : Fin (l+1),if i.val<j.val then (E i)ᴴ *ᵥ z i else 0)=
      ∑ i : Fin (l+1),if i.val<j.val then v i else 0 := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp only [hStar,star_zero]
  rw [hSum]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simpa only [Fin.val_last,Fin.isLt,ite_true] using hClose.symm
  | cast i =>
    rw [Fin.snoc_castSucc,sum_ginibreFramePrefix_eq_sum_prefixBonds,prefixBonds,Finset.sum_filter]
    rfl

end NHBandPoisson
