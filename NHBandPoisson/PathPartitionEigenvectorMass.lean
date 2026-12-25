module

public import NHBandPoisson.PathPartitionBlockLabels
public import NHBandPoisson.PeriodicBlockBallLocalization
public import NHBandPoisson.PeriodicEigenlineWindowCollarBound
public import NHBandPoisson.SimultaneousWindowEigenlineMarks

/-! A unit eigenvector with a high-mass block ball and little mass
in the boundary collar has a unique high-mass path piece. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

variable {W L : ℕ}

theorem OpenPathPartition.leafBlocks_disjoint (P : OpenPathPartition L) {i j : P.Leaf} (h : i≠j) :
    Disjoint (P.leafBlocks i) (P.leafBlocks j) := by
  rw [Finset.disjoint_left]
  intro b hb hc
  exact h (((P.mem_leafBlocks_iff_blockLeaf_eq i b).mp hb).symm.trans
    ((P.mem_leafBlocks_iff_blockLeaf_eq j b).mp hc))

theorem OpenPathPartition.existsUnique_highMass_leaf_of_blockBall_and_collar
    [NeZero L] (P : OpenPathPartition L) {v : BandVector W L} (hv : totalMass v=1)
    {ε : ℝ} (hε : ε<1/2) {r : ℕ}
    (hBall : ∃ c : Fin L,1-ε≤∑ b∈cyclicBlockBall c r,blockMass v b)
    (hCollar : (∑ b∈cyclicLabelCollar P.blockLeaf (2*r),blockMass v b)≤1/4) :
    ∃! i : P.Leaf,1-ε≤∑ b∈P.leafBlocks i,blockMass v b := by
  classical
  obtain ⟨c,hc⟩ := hBall
  have h₀ (b : Fin L) : 0≤blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCenter : c∉cyclicLabelCollar P.blockLeaf r := by
    intro h
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg
      (cyclicBlockBall_subset_cyclicLabelCollar_of_mem h) (fun b _ _ ↦ h₀ b)
    linarith only [hLe,hc,hCollar,hε]
  let i := P.blockLeaf c
  have hSub : cyclicBlockBall c r⊆P.leafBlocks i := by
    intro b hb
    exact (P.mem_leafBlocks_iff_blockLeaf_eq _ _).mpr
      (eq_label_of_mem_cyclicBlockBall_of_notMem_cyclicLabelCollar hCenter hb)
  have hi : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b :=
    hc.trans (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun b _ _ ↦ h₀ b))
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hij
  have hTwo : (∑ b∈P.leafBlocks j,blockMass v b)+(∑ b∈P.leafBlocks i,blockMass v b)≤1 := by
    rw [← Finset.sum_union (P.leafBlocks_disjoint hij),← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ ↦ h₀ b)
  linarith only [hi,hj,hTwo,hε]

def partitionUnitEigenvectorsHighMassEvent (P : OpenPathPartition L) (U : Set ℂ) (ε : ℝ) :
    Set (BandMatrix W L) :=
  {A | (∀ z∈U,∀ v : BandVector W L,totalMass v=1 → RightEigenpair A z v →
    ∃! i : P.Leaf,1-ε≤∑ b∈P.leafBlocks i,blockMass v b) ∧
    (∀ z∈U,∀ v : BandVector W L,totalMass v=1 → LeftEigenpair A z v →
    ∃! i : P.Leaf,1-ε≤∑ b∈P.leafBlocks i,blockMass v b)}

theorem compl_partitionUnitEigenvectorsHighMassEvent_subset [NeZero L]
    (P : OpenPathPartition L) (U : Set ℂ) {ε : ℝ} (hε : ε<1/2) :
    (partitionUnitEigenvectorsHighMassEvent (W:=W) P U ε)ᶜ ⊆
      (eigenlineWindowGoodEvent U (periodicBlockBallLocalizedMarks W L ε))ᶜ ∪
      {A | periodicEigenlineWindowBlockSetFailure U
        (cyclicLabelCollar P.blockLeaf (2*periodicLocalizationBlockRadius W ε)) (1/4) A} := by
  intro A hFail
  by_contra h
  have hGood : A∈eigenlineWindowGoodEvent U (periodicBlockBallLocalizedMarks W L ε) := by
    by_contra h'
    exact h (Or.inl h')
  have hMass : ¬periodicEigenlineWindowBlockSetFailure U
      (cyclicLabelCollar P.blockLeaf (2*periodicLocalizationBlockRadius W ε)) (1/4) A :=
    fun h' ↦ h (Or.inr h')
  obtain ⟨hR,hL⟩ := lineProjector_mem_of_notMem_eigenlineWindowFailures hGood.2.1 hGood.2.2 hGood.1
  apply hFail
  constructor
  · intro z hz v hv hPair
    have hBall := (mem_periodicBlockBallLocalizedMarks_iff W L ε (lineProjector v)).mp (hR z hz v hv hPair)
    simp only [markedBlockMass_lineProjector] at hBall
    apply P.existsUnique_highMass_leaf_of_blockBall_and_collar hv hε hBall
    apply le_of_not_gt
    intro hCollar
    exact hMass (Or.inl ⟨z,hz,v,hv,hPair,hCollar⟩)
  · intro z hz v hv hPair
    have hBall := (mem_periodicBlockBallLocalizedMarks_iff W L ε (lineProjector v)).mp (hL z hz v hv hPair)
    simp only [markedBlockMass_lineProjector] at hBall
    apply P.existsUnique_highMass_leaf_of_blockBall_and_collar hv hε hBall
    apply le_of_not_gt
    intro hCollar
    exact hMass (Or.inr ⟨z,hz,v,hv,hPair,hCollar⟩)

end NHBandPoisson
