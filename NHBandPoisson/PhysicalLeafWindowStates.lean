module

public import NHBandPoisson.MaskedWindowStates
public import NHBandPoisson.PhysicalLeafWindowCounts
public import NHBandPoisson.MatchingConfigurationCongruence

/-! The measured right and left eigenline positions can be represented
by finite window states, with the actual path labels. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix ComplexConjugate Classical

namespace NHBandPoisson

open FinitePlanarPoisson

variable {W L : ℕ}

def physicalRightLeafWindowState (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z a : ℂ) (B : Set ℂ) (ε : ℝ) (A : BandMatrix W L) : State :=
  windowState B (maskedPositions (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) a
    (fun j ↦ 1-ε≤orderedRightLineLeafMass P i j A))

def physicalLeftLeafWindowState (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z a : ℂ) (B : Set ℂ) (ε : ℝ) (A : BandMatrix W L) : State :=
  windowState B (maskedPositions (fun j ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)) a
    (fun j ↦ 1-ε≤orderedRightLineLeafMass P i j Aᴴ))

private theorem measurable_maskedLeafWindowState (P : OpenPathPartition L) (i : P.Leaf)
    {f : ℂ→ℂ} (hf : Measurable f) (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) :
    Measurable (fun A : BandMatrix W L ↦
      windowState B (maskedPositions (fun j ↦ f (orderedEigenvalues A j)) a
        (fun j ↦ 1-ε≤orderedRightLineLeafMass P i j A))) := by
  apply (measurable_windowState hB).comp
  apply Measurable.of_eval
  intro j
  unfold maskedPositions
  exact (hf.comp (measurable_orderedEigenvalues.eval (a:=j))).ite
    (measurableSet_le measurable_const (measurable_orderedRightLineLeafMass P i j)) measurable_const

theorem measurable_physicalRightLeafWindowState (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) :
    Measurable (physicalRightLeafWindowState (W:=W) P i s z a B ε) :=
  measurable_maskedLeafWindowState P i ((measurable_id.sub_const z).const_mul (s:ℂ)) a hB ε

theorem measurable_physicalLeftLeafWindowState (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) (ε : ℝ) :
    Measurable (physicalLeftLeafWindowState (W:=W) P i s z a B ε) := by
  have hF : Measurable (fun w : ℂ ↦ (s:ℂ)*(conj w-z)) :=
    ((measurable_id.sub_const z).const_mul (s:ℂ)).comp Complex.conjCLE.continuous.measurable
  exact (measurable_maskedLeafWindowState P i hF a hB ε).comp (continuous_adjoint W L).measurable

theorem configuration_physicalLeftLeafWindowState_eq_right (P : OpenPathPartition L) (i : P.Leaf)
    (s : ℝ) (z : ℂ) {a : ℂ} {B : Set ℂ} (hB : MeasurableSet B) (ha : a∉B)
    {ε r : ℝ} (hε : ε<1/2) (A : BandMatrix W L)
    (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable)
    (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    configuration (physicalLeftLeafWindowState P i s z a B ε A)=
      configuration (physicalRightLeafWindowState P i s z a B ε A) := by
  apply PlanarVagueMeasure.ext_measure
  apply Measure.ext
  intro D hD
  unfold physicalLeftLeafWindowState physicalRightLeafWindowState
  rw [measure_configuration_maskedWindowState hB hD ha,measure_configuration_maskedWindowState hB hD ha]
  let g (w : ℂ) : ℝ≥0∞ := if (s:ℂ)*(w-z)∈D∩B ∧
    ∃ u : BandVector W L,totalMass u=1 ∧ (RightEigenpair A w u ∨ LeftEigenpair A w u) ∧
      1-ε≤∑ b∈P.leafBlocks i,blockMass u b then 1 else 0
  have hTerm (w : ℂ) (v : BandVector W L) (hv : totalMass v=1)
      (he : RightEigenpair A w v ∨ LeftEigenpair A w v) :
      (if (s:ℂ)*(w-z)∈D∩B ∧ 1-ε≤∑ b∈P.leafBlocks i,blockMass v b then 1 else 0)=g w := by
    by_cases hw : (s:ℂ)*(w-z)∈D∩B
    · have h := highMass_leaf_iff_exists_of_physicalMatching P i s z B hε A hMatch hw.2 hv he
      simp only [g,hw,true_and,h]
    · unfold g
      rw [ite_eq_right (fun h ↦ hw h.1),ite_eq_right (fun h ↦ hw h.1)]
  calc
    _=∑ j,g (conj (orderedEigenvalues Aᴴ j)) := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨v,hv,hR,hProj⟩ := orderedRightLine_spec hSep' j
      let w := conj (orderedEigenvalues Aᴴ j)
      have hw : Complex.conjCLE w=orderedEigenvalues Aᴴ j := by
        change conj (conj (orderedEigenvalues Aᴴ j))=_
        exact star_star _
      have hL : LeftEigenpair A w v := by
        unfold LeftEigenpair
        rwa [hw]
      rw [orderedRightLineLeafMass_lineProjector P i hProj]
      exact hTerm w v hv (Or.inr hL)
    _=∑ j,g (orderedEigenvalues A j) := by
      rw [sum_orderedEigenvalues_adjoint A (fun w ↦ g (conj w))]
      simp only [starRingEnd_apply,star_star]
    _=_ := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨v,hv,hR,hProj⟩ := orderedRightLine_spec hSep j
      rw [orderedRightLineLeafMass_lineProjector P i hProj]
      exact (hTerm _ v hv (Or.inl hR)).symm

theorem matchesWithin_physicalRightLeafWindowState_maskedCut
    (P : OpenPathPartition L) (i : P.Leaf) (s : ℝ) (z : ℂ) {a : ℂ} {B : Set ℂ} (ha : a∉B)
    {ε r : ℝ} (hε : ε<1/2) (A : BandMatrix W L) (hSep : A.charpoly.Separable)
    (hMatch : HasPhysicalLeafMatching P s z B ε r A) :
    MatchesWithin r (physicalRightLeafWindowState P i s z a B ε A)
      (windowState B (maskedPositions (P.unfoldedRingLeafEigenvalues s z A) a (fun j ↦ j.fst=i))) := by
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y := P.unfoldedRingLeafEigenvalues s z A
  obtain ⟨e,hE⟩ := hMatch
  apply matchesWithin_maskedWindowStates_of_matching ha x y _ _ e (fun j ↦ (hE j).1)
  intro j
  obtain ⟨v,hv,hR,hProj⟩ := orderedRightLine_spec hSep j.val
  have hM := (hE j).2 v hv (Or.inl hR)
  change 1-ε≤orderedRightLineLeafMass P i j.val A ↔ (e j).val.1=i
  rw [orderedRightLineLeafMass_lineProjector P i hProj]
  exact ⟨fun h ↦ eq_highMass_leaf_of_two P hv hε hM h,fun h ↦ h ▸ hM⟩

theorem configuration_maskedCut_eq_leafWindowState
    (P : OpenPathPartition L) (i : P.Leaf) (s : ℝ) (z : ℂ) {a : ℂ} {B : Set ℂ}
    (hB : MeasurableSet B) (ha : a∉B) (A : BandMatrix W L) :
    configuration (windowState B (maskedPositions (P.unfoldedRingLeafEigenvalues s z A) a (fun j ↦ j.fst=i)))=
      configuration (windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) i) j-z))) := by
  apply PlanarVagueMeasure.ext_measure
  apply Measure.ext
  intro D hD
  rw [measure_configuration_maskedWindowState hB hD ha,measure_configuration_windowState_eq_restrict B hB,
    Measure.restrict_apply hD,Fintype.sum_sigma,Finset.sum_eq_single i]
  · change (∑ j,if (s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) i) j-z)∈D∩B ∧ i=i then (1:ℝ≥0∞) else 0)=
      (∑ j,Measure.dirac ((s:ℂ)*(orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) i) j-z))) (D∩B)
    rw [Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.dirac_apply' _ (hD.inter hB)]
    simp [indicator]
  · intro k _ hki
    simp [hki]
  · simp

end NHBandPoisson
