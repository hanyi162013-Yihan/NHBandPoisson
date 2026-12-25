module

public import NHBandPoisson.PathPartitionEigenvectorMass

/-! A right eigenline can be counted at the path piece that contains
most of its mass. The difference from weighting by its actual mass
is small whenever every eigenline in the window has a large-mass piece. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

variable {W L : ℕ}

def orderedRightLineLeafMass (P : OpenPathPartition L) (i : P.Leaf)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) : ℝ :=
  ∑ b∈P.leafBlocks i,markedBlockMass (orderedRightLine A j) b

theorem measurable_orderedRightLineLeafMass (P : OpenPathPartition L) (i : P.Leaf)
    (j : Fin (Fintype.card (Site W L))) :
    Measurable (orderedRightLineLeafMass P i j : BandMatrix W L → ℝ) :=
  Finset.measurable_fun_sum _ fun b _ ↦
    (continuous_markedBlockMass b).measurable.comp (measurable_orderedRightLine j)

theorem orderedRightLineLeafMass_lineProjector (P : OpenPathPartition L) (i : P.Leaf)
    {A : BandMatrix W L} {j : Fin (Fintype.card (Site W L))} {v : BandVector W L}
    (h : orderedRightLine A j=lineProjector v) :
    orderedRightLineLeafMass P i j A=∑ b∈P.leafBlocks i,blockMass v b := by
  simp only [orderedRightLineLeafMass,h,markedBlockMass_lineProjector]

theorem orderedRightLineLeafMass_nonneg_le_one (P : OpenPathPartition L) (i : P.Leaf)
    (j : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    0≤orderedRightLineLeafMass P i j A ∧ orderedRightLineLeafMass P i j A≤1 := by
  have hNonneg b := (markedBlockMass_orderedRightLine_nonneg_le_one A j b).1
  refine ⟨Finset.sum_nonneg fun b _ ↦ hNonneg b,?_⟩
  by_cases h : A.charpoly.Separable
  · rw [← sum_markedBlockMass_orderedRightLine_eq_one h j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ ↦ hNonneg b)
  · simp [orderedRightLineLeafMass,orderedRightLine,h,markedBlockMass]

theorem orderedRightLineLeafMass_add_le_one (P : OpenPathPartition L) {i i' : P.Leaf} (hii : i≠i')
    {A : BandMatrix W L} (hA : A.charpoly.Separable) (j : Fin (Fintype.card (Site W L))) :
    orderedRightLineLeafMass P i j A+orderedRightLineLeafMass P i' j A≤1 := by
  unfold orderedRightLineLeafMass
  rw [← Finset.sum_union (P.leafBlocks_disjoint hii),← sum_markedBlockMass_orderedRightLine_eq_one hA j]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun b _ _ ↦ (markedBlockMass_orderedRightLine_nonneg_le_one A j b).1)

def periodicRightLeafWindowCount (P : OpenPathPartition L) (i : P.Leaf)
    (U : Set ℂ) (ε : ℝ) (A : BandMatrix W L) : ℝ :=
  ∑ j,U.indicator (1:ℂ→ℝ) (orderedEigenvalues A j)*
    (if 1-ε≤orderedRightLineLeafMass P i j A then (1:ℝ) else 0)

def periodicRightLeafWindowReadoutFailure (P : OpenPathPartition L) (U : Set ℂ) (ε : ℝ) :
    Set (BandMatrix W L) :=
  {A | ¬A.charpoly.Separable ∨
    ∃ j,orderedEigenvalues A j∈U ∧ ∀ i : P.Leaf,orderedRightLineLeafMass P i j A<1-ε}

theorem measurableSet_periodicRightLeafWindowReadoutFailure (P : OpenPathPartition L)
    {U : Set ℂ} (hU : MeasurableSet U) (ε : ℝ) :
    MeasurableSet (periodicRightLeafWindowReadoutFailure (W:=W) P U ε) := by
  have he : periodicRightLeafWindowReadoutFailure (W:=W) P U ε=
      {A | A.charpoly.Separable}ᶜ ∪
      ⋃ j : Fin (Fintype.card (Site W L)),{A | orderedEigenvalues A j∈U} ∩
        ⋂ i : P.Leaf,{A | orderedRightLineLeafMass P i j A<1-ε} := by
    ext A
    simp [periodicRightLeafWindowReadoutFailure]
  rw [he]
  exact measurableSet_charpoly_separable.compl.union (MeasurableSet.iUnion fun j ↦
    (((measurable_orderedEigenvalues.eval (a:=j)) hU).inter (MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_orderedRightLineLeafMass P i j) measurable_const)))

theorem ae_periodicRightLeafWindowReadoutFailure_le_partitionFailure (hW : 0<W)
    (P : OpenPathPartition L) (U : Set ℂ) (ε : ℝ) :
    ∀ᵐ A ∂matrixLaw W L,A∈periodicRightLeafWindowReadoutFailure P U ε →
      A∉partitionUnitEigenvectorsHighMassEvent P U ε := by
  filter_upwards [ae_charpoly_separable (ℓ:=L) hW] with A hA
  rintro (hBad | ⟨j,hj,hBad⟩)
  · exact (hBad hA).elim
  · intro hGood
    obtain ⟨v,hv,hPair,hP⟩ := orderedRightLine_spec hA j
    obtain ⟨i,hi,_⟩ := hGood.1 _ hj v hv hPair
    exact (not_lt_of_ge (by rwa [orderedRightLineLeafMass_lineProjector P i hP])) (hBad i)

theorem measurable_periodicRightLeafWindowCount (P : OpenPathPartition L) (i : P.Leaf)
    {U : Set ℂ} (hU : MeasurableSet U) (ε : ℝ) :
    Measurable (periodicRightLeafWindowCount P i U ε : BandMatrix W L → ℝ) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_const.indicator hU).comp (measurable_orderedEigenvalues.eval (a:=j))).mul
    (measurable_const.ite (measurableSet_le measurable_const (measurable_orderedRightLineLeafMass P i j))
      measurable_const)

theorem periodicRightLeafWindowCount_nonneg_le (P : OpenPathPartition L) (i : P.Leaf)
    (U : Set ℂ) (ε : ℝ) (A : BandMatrix W L) :
    0≤periodicRightLeafWindowCount P i U ε A ∧
      periodicRightLeafWindowCount P i U ε A≤(eigenvalueCountIn A U:ℝ) := by
  have hWeight (j : Fin (Fintype.card (Site W L))) :
      0≤U.indicator (1:ℂ→ℝ) (orderedEigenvalues A j) := by
    by_cases h : orderedEigenvalues A j∈U <;> simp [h]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hWeight j) (by split <;> norm_num),?_⟩
  rw [eigenvalueCountIn_cast_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_right (hWeight j)
      (show (if 1-ε≤orderedRightLineLeafMass P i j A then (1:ℝ) else 0)≤1 by split <;> norm_num)

open Classical in
theorem abs_periodicRightLeafWindowCount_sub_mass_le (P : OpenPathPartition L) (i : P.Leaf)
    (U : Set ℂ) {ε : ℝ} (hε : 0≤ε) (A : BandMatrix W L) :
    |periodicRightLeafWindowCount P i U ε A-rightEigenlineWindowBlockSetMass U (P.leafBlocks i) A|≤
      (if A∈periodicRightLeafWindowReadoutFailure P U ε then 1 else ε)*(eigenvalueCountIn A U:ℝ) := by
  classical
  set D := periodicRightLeafWindowReadoutFailure (W:=W) P U ε
  let g (j : Fin (Fintype.card (Site W L))) := U.indicator (1:ℂ→ℝ) (orderedEigenvalues A j)
  let m (j : Fin (Fintype.card (Site W L))) := orderedRightLineLeafMass P i j A
  let u (j : Fin (Fintype.card (Site W L))) : ℝ := if 1-ε≤m j then 1 else 0
  let K : ℝ := if A∈D then 1 else ε
  have hCount : (eigenvalueCountIn A U:ℝ)=∑ j,g j := by
    rw [eigenvalueCountIn_cast_eq_sum]
    rfl
  have hMass : rightEigenlineWindowBlockSetMass U (P.leafBlocks i) A=∑ j,g j*m j := by
    unfold rightEigenlineWindowBlockSetMass
    apply Finset.sum_congr rfl
    intro j _
    simp only [rightEigenlineWindowBlockMass,← Finset.mul_sum]
    rfl
  have hTerm (j : Fin (Fintype.card (Site W L))) :
      |g j*(u j-m j)|≤K*g j := by
    by_cases hj : orderedEigenvalues A j∈U
    · have hInd : g j=1 := indicator_of_mem hj _
      rw [hInd,one_mul,mul_one]
      obtain ⟨hm₀,hm₁⟩ := orderedRightLineLeafMass_nonneg_le_one P i j A
      by_cases hLocal : 1-ε≤m j
      · rw [show u j=1 from ite_eq_left hLocal,abs_of_nonneg (sub_nonneg.mpr hm₁)]
        by_cases hBad : A∈D
        · exact (sub_le_self _ hm₀).trans_eq (ite_eq_left hBad).symm
        · rw [show K=ε from ite_eq_right hBad]
          linarith
      · rw [show u j=0 from ite_eq_right hLocal,zero_sub,abs_neg,abs_of_nonneg hm₀]
        by_cases hBad : A∈D
        · exact hm₁.trans_eq (ite_eq_left hBad).symm
        · rw [show K=ε from ite_eq_right hBad]
          have hA : A.charpoly.Separable := by by_contra h; exact hBad (Or.inl h)
          obtain ⟨i',hi'⟩ : ∃ i' : P.Leaf,1-ε≤orderedRightLineLeafMass P i' j A := by
            by_contra! h
            exact hBad (Or.inr ⟨j,hj,h⟩)
          have hi : i≠i' := by
            intro h
            subst i'
            exact hLocal hi'
          have hs := orderedRightLineLeafMass_add_le_one P hi hA j
          change m j+orderedRightLineLeafMass P i' j A≤1 at hs
          linarith only [hs,hi']
    · rw [show g j=0 from indicator_of_notMem hj _,zero_mul,mul_zero,abs_zero]
  rw [hMass,hCount]
  change |(∑ j,g j*u j)-(∑ j,g j*m j)|≤K*∑ j,g j
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  simpa only [← mul_sub] using (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hTerm j)

end NHBandPoisson
