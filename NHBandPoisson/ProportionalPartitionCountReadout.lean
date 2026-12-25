module

public import NHBandPoisson.ProportionalPartitionCountDisagreement
public import NHBandPoisson.ProportionalOpenBorelCountLimit
public import NHBandPoisson.ProportionalPoissonSampleConfiguration

/-! Reading a finite window family from a partition process reads the
independent leaf counts and their two parent sums. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
def familyWindowCountVector {K : Type*} (B : J → Set ℂ) (q : K → PlanarVagueMeasure) (i : K) : J → ℕ :=
  planarVagueWindowCountVector B (q i)

omit [Fintype I] [Fintype J] in
theorem measurable_familyWindowCountVector {K : Type*} (B : J → Set ℂ) (hB : ∀ j,MeasurableSet (B j)) :
    Measurable (familyWindowCountVector (K:=K) B) :=
  Measurable.of_eval fun i ↦ (measurable_planarVagueWindowCountVector B hB).comp (measurable_pi_apply i)

omit [Fintype I] [Fintype J] in
theorem planarVagueWindowCountVector_ofFinite {K : Type*} [Fintype K]
    (x : K → ℂ) (B : J → Set ℂ) (hB : ∀ j,MeasurableSet (B j)) (j : J) :
    planarVagueWindowCountVector B (ofFinite x) j=finitePointWindowCount x (B j) := by
  unfold planarVagueWindowCountVector
  rw [measure_ofFinite_eq_windowCount x (hB j),ENNReal.toReal_natCast,Nat.floor_natCast]

omit [Fintype J] in
def withSummedParentCounts (q : I → J → ℕ) : Option (Option I) → J → ℕ :=
  fun j ↦ j.elim (sumCountVectors q) (fun k ↦ k.elim (sumCountVectors q) q)

theorem measurable_withSummedParentCounts :
    Measurable (withSummedParentCounts (I:=I) (J:=J)) :=
  Measurable.of_discrete

theorem planarVagueWindowCountVector_superpose
    (q : I → PlanarVagueMeasure) (B : J → Set ℂ)
    (h : ∀ i j,((planarVagueWindowCountVector B (q i) j:ℕ):ℝ≥0∞)=(q i).measure (B j)) :
    planarVagueWindowCountVector B (superpose q)=sumCountVectors (familyWindowCountVector B q) := by
  funext j
  change ⌊((∑ i,(q i).measure) (B j)).toReal⌋₊=∑ i,planarVagueWindowCountVector B (q i) j
  rw [Measure.finsetSum_apply]
  simp_rw [← h]
  rw [← Nat.cast_sum,ENNReal.toReal_natCast,Nat.floor_natCast]

omit [Fintype J] in
theorem OpenPathPartition.sum_labeledLeafWindowCountVector_ring {W L : ℕ}
    (P : OpenPathPartition L) (e : I ≃ P.Leaf) (s : ℝ) (z : ℂ) (B : J → Set ℂ)
    (hB : ∀ j,MeasurableSet (B j)) (A : BandMatrix W L) (j : J) :
    (∑ i,planarVagueWindowCountVector B (P.labeledLeafConfiguration e s z (cutPeriodicWrap A) i) j)=
      ∑ l : P.Leaf,scaledBandWindowCount s z (B j) (P.leafMatrix (cutPeriodicWrap A) l) := by
  simp_rw [OpenPathPartition.labeledLeafConfiguration,planarVagueWindowCountVector_ofFinite _ B hB j]
  exact e.sum_comp (fun l ↦ scaledBandWindowCount s z (B j) (P.leafMatrix (cutPeriodicWrap A) l))

theorem map_independentProportionalPlanarPoissonLaw_familyWindowCountVector
    (p : I → Ioi (0:ℝ)) (B : J → Set ℂ) (hB : ∀ j,MeasurableSet (B j)) :
    (independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure)).map
        (familyWindowCountVector B)=
      Measure.pi (fun i ↦
        (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B)) := by
  change (Measure.pi (fun i ↦ (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure))).map
    (fun q i ↦ planarVagueWindowCountVector B (q i))=_
  exact Measure.pi_map_pi (fun _ ↦ (measurable_planarVagueWindowCountVector B hB).aemeasurable)

theorem map_proportionalRingOpenPartitionPoissonLaw_familyWindowCountVector
    (p : I → Ioi (0:ℝ)) (B : J → Set ℂ) (hB : ∀ j,MeasurableSet (B j))
    (hBb : ∀ j,Bornology.IsBounded (B j)) :
    (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I)→PlanarVagueMeasure)).map
      (familyWindowCountVector B)=
    (Measure.pi (fun i ↦
      (proportionalPlanarPoissonLaw (p i) : Measure PlanarVagueMeasure).map (planarVagueWindowCountVector B))).map
      withSummedParentCounts := by
  let P := Measure.pi (fun _ : I ↦ PlanarPoissonSample.law)
  let G := proportionalPoissonSampleConfiguration p
  have hG : Measurable G := measurable_proportionalPoissonSampleConfiguration p
  let T := (independentProportionalPlanarPoissonLaw p : Measure (I→PlanarVagueMeasure))
  have hMap : P.map G=T := map_proportionalPoissonSampleConfiguration p
  have hn (x : I → PlanarPoissonSample.State) (i : I) (j : J) :
      ((planarVagueWindowCountVector B (G x i) j:ℕ):ℝ≥0∞)=(G x i).measure (B j) := by
    let r := inverseSqrtScale (p i)
    let U := (fun w : ℂ ↦ (r:ℝ) • w) ⁻¹' (B j)
    have he : (G x i).measure (B j)=PlanarPoissonSample.atoms (x i) U :=
      Measure.map_apply (measurable_const_smul _) (hB j)
    obtain ⟨k,hk⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded (x i)
      (measurable_const_smul _ (hB j)) (isBounded_smul_preimage_of_pos r.property (hBb j))
    unfold planarVagueWindowCountVector
    rw [he,hk,ENNReal.toReal_natCast,Nat.floor_natCast]
  let F := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  have hF : Measurable F := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  have hA := measurable_familyWindowCountVector (K:=Option (Option I)) B hB
  have hL := measurable_familyWindowCountVector (K:=I) B hB
  have hEval : (familyWindowCountVector B ∘ F) ∘ G=withSummedParentCounts ∘ (familyWindowCountVector B ∘ G) := by
    funext x i
    have hAdd := planarVagueWindowCountVector_superpose (G x) B (hn x)
    cases i with
    | none => exact hAdd
    | some i =>
      cases i with
      | none => exact hAdd
      | some i => rfl
  change (T.map F).map (familyWindowCountVector B)=_
  rw [Measure.map_map hA hF,← hMap,Measure.map_map (hA.comp hF) hG,hEval,
    ← Measure.map_map measurable_withSummedParentCounts (hL.comp hG),
    ← Measure.map_map hL hG,hMap,map_independentProportionalPlanarPoissonLaw_familyWindowCountVector p B hB]

end NHBandPoisson
