module

public import NHBandPoisson.PhysicalLeafMatching
public import NHBandPoisson.PeriodicLeftLeafEigenlineMeanLimit

/-! The physical matching identifies all counts by high-mass piece
with the corresponding cut-path counts in the observation window. -/

@[expose] public section

noncomputable section

open Set
open scoped Matrix ComplexConjugate

namespace NHBandPoisson

open FinitePlanarPoisson

variable {W L : ℕ}

theorem eq_highMass_leaf_of_two (P : OpenPathPartition L) {v : BandVector W L}
    (hv : totalMass v=1) {ε : ℝ} (hε : ε<1/2) {i j : P.Leaf}
    (hi : 1-ε≤∑ b∈P.leafBlocks i,blockMass v b)
    (hj : 1-ε≤∑ b∈P.leafBlocks j,blockMass v b) : i=j := by
  by_contra hne
  have hMass : (∑ b∈P.leafBlocks i,blockMass v b)+(∑ b∈P.leafBlocks j,blockMass v b)≤1 := by
    rw [← Finset.sum_union (P.leafBlocks_disjoint hne),← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

theorem exists_index_of_orientedEigenpair (A : BandMatrix W L) (w : ℂ) {v : BandVector W L}
    (hv : totalMass v=1) (he : RightEigenpair A w v ∨ LeftEigenpair A w v) :
    ∃ j,orderedEigenvalues A j=w := by
  have hRoot : A.charpoly.IsRoot w := by
    rcases he with hR | hL
    · exact (exists_unit_rightEigenpair_iff_isRoot A w).mp ⟨v,hv,hR⟩
    · have hMass : totalMass (star v)=1 := by
        simpa only [totalMass_eq_sum_site,Pi.star_apply,norm_star] using hv
      have hPair : RightEigenpair Aᵀ w (star v) := by
        rw [RightEigenpair,Matrix.mulVec_transpose]
        exact (leftEigenpair_iff_row A w v).mp hL
      simpa only [Matrix.charpoly_transpose] using
        (exists_unit_rightEigenpair_iff_isRoot Aᵀ w).mp ⟨star v,hMass,hPair⟩
  exact (mem_roots_iff_exists_orderedEigenvalues A w).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)

theorem highMass_leaf_iff_exists_of_physicalMatching (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z : ℂ) (B : Set ℂ) {ε r : ℝ} (hε : ε<1/2) (A : BandMatrix W L)
    (hMatch : HasPhysicalLeafMatching P s z B ε r A) {w : ℂ} (hw : (s:ℂ)*(w-z)∈B)
    {v : BandVector W L} (hv : totalMass v=1) (he : RightEigenpair A w v ∨ LeftEigenpair A w v) :
    (1-ε≤∑ b∈P.leafBlocks i,blockMass v b) ↔
      ∃ u : BandVector W L,totalMass u=1 ∧ (RightEigenpair A w u ∨ LeftEigenpair A w u) ∧
        1-ε≤∑ b∈P.leafBlocks i,blockMass u b := by
  refine ⟨fun h ↦ ⟨v,hv,he,h⟩,?_⟩
  obtain ⟨e,hE⟩ := hMatch
  obtain ⟨j,hj⟩ := exists_index_of_orientedEigenpair A w hv he
  let x k := (s:ℂ)*(orderedEigenvalues A k-z)
  let j' : ↥(selectedIndices B x) := ⟨j,(mem_selectedIndices_iff B x j).mpr (by simpa only [x,hj] using hw)⟩
  intro ⟨u,hu,hU,hm⟩
  have hu' := (hE j').2 u hu (by simpa only [show orderedEigenvalues A j'.val=w from hj] using hU)
  have hSame := eq_highMass_leaf_of_two P hu hε hm hu'
  rw [hSame]
  exact (hE j').2 v hv (by simpa only [show orderedEigenvalues A j'.val=w from hj] using he)

theorem periodicLeftLeafWindowCount_eq_right_of_physicalMatching (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z : ℂ) (B : Set ℂ) {ε r : ℝ} (hε : ε<1/2) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
    periodicLeftLeafWindowCount P i U ε A=periodicRightLeafWindowCount P i U ε A := by
  classical
  intro U
  let g (w : ℂ) : ℝ := if w∈U ∧
    ∃ u : BandVector W L,totalMass u=1 ∧ (RightEigenpair A w u ∨ LeftEigenpair A w u) ∧
      1-ε≤∑ b∈P.leafBlocks i,blockMass u b then 1 else 0
  have hTerm (w : ℂ) (v : BandVector W L) (hv : totalMass v=1)
      (he : RightEigenpair A w v ∨ LeftEigenpair A w v) :
      U.indicator (1:ℂ→ℝ) w*(if 1-ε≤∑ b∈P.leafBlocks i,blockMass v b then 1 else 0)=g w := by
    by_cases hw : w∈U
    · have h := highMass_leaf_iff_exists_of_physicalMatching P i s z B hε A hMatch hw hv he
      simp only [g,hw,true_and,indicator_of_mem hw,Pi.one_apply,one_mul,h]
    · simp [g,hw]
  calc
    _=∑ j,g (conj (orderedEigenvalues Aᴴ j)) := by
      unfold periodicLeftLeafWindowCount periodicRightLeafWindowCount
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨v,hv,he,hProj⟩ := orderedRightLine_spec hSep' j
      let w := conj (orderedEigenvalues Aᴴ j)
      have hw : Complex.conjCLE w=orderedEigenvalues Aᴴ j := by
        change conj (conj (orderedEigenvalues Aᴴ j))=_
        exact star_star _
      have hL : LeftEigenpair A w v := by
        unfold LeftEigenpair
        rwa [hw]
      rw [orderedRightLineLeafMass_lineProjector P i hProj]
      have hInd : (Complex.conjCLE ⁻¹' U).indicator (1:ℂ→ℝ) (orderedEigenvalues Aᴴ j)=U.indicator (1:ℂ→ℝ) w := by
        by_cases h : w∈U
        · rw [indicator_of_mem h,indicator_of_mem (show orderedEigenvalues Aᴴ j∈Complex.conjCLE ⁻¹' U from h)]
          rfl
        · rw [indicator_of_notMem h,indicator_of_notMem (show orderedEigenvalues Aᴴ j∉Complex.conjCLE ⁻¹' U from h)]
      rw [hInd]
      exact hTerm w v hv (Or.inr hL)
    _=∑ j,g (orderedEigenvalues A j) := by
      rw [sum_orderedEigenvalues_adjoint A (fun w ↦ g (conj w))]
      simp only [starRingEnd_apply,star_star]
    _=_ := by
      unfold periodicRightLeafWindowCount
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨v,hv,he,hProj⟩ := orderedRightLine_spec hSep j
      rw [orderedRightLineLeafMass_lineProjector P i hProj]
      exact (hTerm _ v hv (Or.inl he)).symm

theorem periodicRightLeafWindowCount_eq_cut_count_of_physicalMatching (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z : ℂ) (B : Set ℂ) {ε r : ℝ} (hε : ε<1/2) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
    periodicRightLeafWindowCount P i U ε A=
      (scaledBandWindowCount s z B (P.leafMatrix (cutPeriodicWrap A) i):ℝ) := by
  classical
  intro U
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y := P.unfoldedRingLeafEigenvalues s z A
  let g (j : Fin (Fintype.card (Site W L))) : ℝ :=
    if 1-ε≤orderedRightLineLeafMass P i j A then 1 else 0
  let f (l : P.LeafEigenvalue W) : ℝ := if l.1=i then 1 else 0
  obtain ⟨e,hE⟩ := hMatch
  calc
    _=∑ j∈selectedIndices B x,g j := by
      unfold periodicRightLeafWindowCount selectedIndices
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : x j∈B
      · rw [indicator_of_mem (show orderedEigenvalues A j∈U from hj),ite_eq_left hj,Pi.one_apply,one_mul]
      · rw [indicator_of_notMem (show orderedEigenvalues A j∉U from hj),ite_eq_right hj,zero_mul]
    _=∑ j : ↥(selectedIndices B x),f (e j).val := by
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨v,hv,he,hProj⟩ := orderedRightLine_spec hSep j.val
      have hM := (hE j).2 v hv (Or.inl he)
      have heq : 1-ε≤orderedRightLineLeafMass P i j.val A ↔ (e j).val.1=i := by
        rw [orderedRightLineLeafMass_lineProjector P i hProj]
        exact ⟨fun h ↦ eq_highMass_leaf_of_two P hv hε hM h,
          fun h ↦ h ▸ hM⟩
      simp only [g,f,heq]
    _=∑ l : ↥(selectedIndices B y),f l.val := e.sum_comp (fun l ↦ f l.val)
    _=_ := by
      rw [Finset.sum_coe_sort,scaledBandWindowCount_cast_eq_sum]
      unfold selectedIndices
      rw [Finset.sum_filter,Fintype.sum_sigma,Finset.sum_eq_single i]
      · apply Finset.sum_congr rfl
        intro j _
        change (if y ⟨i,j⟩∈B then f ⟨i,j⟩ else 0)=B.indicator (1:ℂ→ℝ) (y ⟨i,j⟩)
        by_cases h : y ⟨i,j⟩∈B
        · simp [f,h]
        · simp [h]
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro l _
        simp [f,hj]
      · simp

end NHBandPoisson
