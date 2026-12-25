module

public import NHBandPoisson.PeriodicPartitionCutEdges
public import NHBandPoisson.PeriodicEigenlineBlockBarycenter

/-! A localized block-mass maximizer belongs to the same dominant
piece as the barycenter approximation. -/

@[expose] public section

noncomputable section

open Set

namespace NHBandPoisson.OpenPathPartition

variable {W L : ℕ} [NeZero L]

theorem blockBall_subset_maximizerLeaf (P : OpenPathPartition L) {c : Fin L} {r : ℕ}
    (hAway : c∉cyclicEdgeCollar P.periodicCutEdges r) :
    cyclicBlockBall c r⊆P.leafBlocks (P.blockLeaf c) := by
  have hBoundary : cyclicLabelBoundary P.blockLeaf⊆P.periodicCutEdges := fun _ h ↦ Finset.mem_insert_of_mem h
  have hClear : c∉cyclicLabelCollar P.blockLeaf r := fun h ↦
    hAway (cyclicLabelCollar_subset_cyclicEdgeCollar hBoundary r h)
  exact fun b hb ↦ (P.mem_leafBlocks_iff_blockLeaf_eq _ _).mpr
    (eq_label_of_mem_cyclicBlockBall_of_notMem_cyclicLabelCollar hClear hb)

theorem maximizerLeaf_eq_of_dominantMass (P : OpenPathPartition L) {v : BandVector W L} (hv : totalMass v=1)
    {c : Fin L} {r : ℕ} (hAway : c∉cyclicEdgeCollar P.periodicCutEdges r)
    (hBall : 1/4<(∑ b∈cyclicBlockBall c r,blockMass v b)) (i : P.Leaf)
    {ε : ℝ} (hε : ε≤1/4) (hMass : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b) :
    P.blockLeaf c=i := by
  have hPos b : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLoc : 1/4<(∑ b∈P.leafBlocks (P.blockLeaf c),blockMass v b) :=
    hBall.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (P.blockBall_subset_maximizerLeaf hAway)
      (fun b _ _ ↦ hPos b))
  by_contra h
  have ht : (∑ b∈P.leafBlocks (P.blockLeaf c),blockMass v b)+(∑ b∈P.leafBlocks i,blockMass v b)≤1 := by
    rw [← Finset.sum_union (P.leafBlocks_disjoint h),← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ ↦ hPos b)
  linarith only [ht,hLoc,hMass,hε]

theorem abs_maximizerCoordinate_sub_barycenter_le (P : OpenPathPartition L) {v : BandVector W L}
    (hv : totalMass v=1) {c : Fin L} {r : ℕ} (hAway : c∉cyclicEdgeCollar P.periodicCutEdges r)
    (hBall : 1/4<(∑ b∈cyclicBlockBall c r,blockMass v b)) (i : P.Leaf)
    {ε : ℝ} (hε : ε≤1/4) (hMass : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b) :
    |blockCoordinate c-blockBarycenter v|≤2*((P.leafLength i:ℝ)/(L:ℝ))+ε := by
  have hLoc := P.maximizerLeaf_eq_of_dominantMass hv hAway hBall i hε hMass
  have hi := (P.mem_leafBlocks_iff_blockLeaf_eq i c).mpr hLoc
  have hC := P.abs_blockCoordinate_sub_leafStart_le i hi
  have hB := P.abs_blockBarycenter_sub_leafStart_le (NeZero.pos L) i hv hMass
  exact (abs_sub_le _ ((P.leafStart i:ℝ)/(L:ℝ)) _).trans
    (by rw [abs_sub_comm ((P.leafStart i:ℝ)/(L:ℝ))]; linarith only [hC,hB])

end NHBandPoisson.OpenPathPartition
