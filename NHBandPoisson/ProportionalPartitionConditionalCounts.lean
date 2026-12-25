module

public import NHBandPoisson.ConditionalEventVariation
public import NHBandPoisson.ProportionalPartitionAllocationLimit

/-! The entire conditional count law of the subpaths converges in
total variation, with multinomial point probabilities. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def periodicWindowTotalEvent (I : Type*) (m : ℕ) :
    Set (Option (Option I) → Fin 1 → ℕ) :=
  {v | v (some none) 0=m}

def subpathWindowCounts (v : Option (Option I) → Fin 1 → ℕ) (i : I) : ℕ :=
  v (some (some i)) 0

def conditionedSubpathWindowCountLaw
    (Q : Measure (Option (Option I) → PlanarVagueMeasure)) (B : Set ℂ) (m : ℕ) : Measure (I → ℕ) :=
  (cond (singleWindowPartitionCountLaw Q B) (periodicWindowTotalEvent I m)).map subpathWindowCounts

theorem proportionalRingOpenSingleWindowCountLaw_real_total
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (m : ℕ) :
    (singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B).real
      (periodicWindowTotalEvent I m)=(poissonMeasure (volume B).toNNReal).real {m} := by
  let R := singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B
  let F (v : Option (Option I) → Fin 1 → ℕ) := v (some none) 0
  have hF : Measurable F := Measurable.of_discrete
  change R.real (F ⁻¹' {m})=_
  rw [measureReal_def,← Measure.map_apply hF (measurableSet_singleton _),← measureReal_def,
    map_proportionalRingOpenSingleWindowCountLaw_periodicParent p hp hB hBb]

theorem proportionalRingOpenSingleWindowCountLaw_real_total_pos
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (ha : 0<volume.real B) (m : ℕ) :
    0<(singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B).real
      (periodicWindowTotalEvent I m) := by
  rw [proportionalRingOpenSingleWindowCountLaw_real_total p hp hB hBb,poissonMeasure_real_singleton]
  have ha' : (0:ℝ)<((volume B).toNNReal:ℝ) := ha
  positivity

theorem conditionedSubpathWindowCountLaw_proportionalPoisson_real_singleton
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (ha : 0<volume.real B) (m : ℕ) (k : I → ℕ) :
    (conditionedSubpathWindowCountLaw (proportionalRingOpenPartitionPoissonLaw p) B m).real {k}=
      if (∑ i,k i)=m then multinomialAllocationWeight (fun i ↦ (p i:ℝ).toNNReal) k else 0 := by
  let Q := singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B
  let E := periodicWindowTotalEvent I m
  let F := subpathWindowCounts (I:=I)
  let D := singleWindowPartitionCounts (I:=I)
  let T := poissonCountVectorLaw (fun i ↦ (p i:ℝ).toNNReal*(volume B).toNNReal)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hF : Measurable F := Measurable.of_discrete
  have hD : Measurable D := Measurable.of_discrete
  have hS : MeasurableSet ({k} : Set (I→ℕ)) := measurableSet_singleton _
  change ((cond Q E).map F).real {k}=_
  rw [cond_map_real_apply Q hE hF hS]
  have hTotal := proportionalRingOpenSingleWindowCountLaw_real_total p hp hB hBb m
  change Q.real E=_ at hTotal
  have hQ : Q=T.map D := proportionalRingOpenSingleWindowCountLaw_eq_poissonAllocation p hB hBb
  rw [hTotal,hQ,measureReal_def,Measure.map_apply hD (hE.inter (hF hS)),← measureReal_def]
  have hPre : D ⁻¹' (E∩F ⁻¹' {k})=if (∑ i,k i)=m then {k} else ∅ := by
    ext j
    change ((∑ i,j i)=m ∧ j=k) ↔ _
    by_cases h : (∑ i,k i)=m
    · rw [ite_eq_left h,mem_singleton_iff]
      exact ⟨And.right,fun hj ↦ ⟨hj.symm ▸ h,hj⟩⟩
    · rw [ite_eq_right h,mem_empty_iff_false]
      exact ⟨fun hj ↦ h (hj.2 ▸ hj.1),False.elim⟩
  rw [hPre]
  split_ifs with h
  · subst m
    apply conditional_multinomialAllocationWeight
    · simpa only [Real.coe_toNNReal _ (p _).property.le] using hp
    · exact_mod_cast ha
  · simp

universe u

def BulkProportionalPartitionConditionalCountLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (B : Set ℂ),MeasurableSet B → Bornology.IsBounded B → 0<volume.real B →
            ∀ m : ℕ,
              let Q := conditionedSubpathWindowCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B m
              let Pₙ n := conditionedSubpathWindowCountLaw (I:=I)
                (ringOpenPartitionJointLaw (W:=W n) (P n) (e n)
                  (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) B m
              IsProbabilityMeasure Q ∧ (∀ᶠ n in atTop,IsProbabilityMeasure (Pₙ n)) ∧
                TendstoUniformly (fun n S ↦ (Pₙ n).real S) (fun S ↦ Q.real S) atTop

theorem bulkProportionalPartitionConditionalCountLimit_of_counts
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u}) :
    BulkProportionalPartitionConditionalCountLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz B hB hBb ha m Q Pₙ
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let R n := singleWindowPartitionCountLaw (I:=I) (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)) B
  let T := singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B
  let E := periodicWindowTotalEvent I m
  let F := subpathWindowCounts (I:=I)
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hF : Measurable F := Measurable.of_discrete
  have hR : Measurable (familyWindowCountVector (K:=Option (Option I)) (fun _ : Fin 1 ↦ B)) :=
    measurable_familyWindowCountVector _ (fun _ ↦ hB)
  let : ∀ n,IsProbabilityMeasure (R n) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hpSum := OpenPathPartition.sum_labeledLeafProportions L P e
    (fun n ↦ (by decide : 0<4).trans_le (hL n)) p hp
  have hPos : 0<T.real E := proportionalRingOpenSingleWindowCountLaw_real_total_pos p hpSum hB hBb ha m
  have hUni : TendstoUniformly (fun n S ↦ (R n).real S) (fun S ↦ T.real S) atTop :=
    hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz 1 (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ hBb)
  have hProba (μ : Measure (Option (Option I) → Fin 1 → ℕ)) [IsFiniteMeasure μ] (hμ : 0<μ.real E) :
      IsProbabilityMeasure ((cond μ E).map F) := by
    have hNonzero : μ E≠0 := fun h ↦ hμ.ne' (by simp [measureReal_def,h])
    let : IsProbabilityMeasure (cond μ E) := cond_isProbabilityMeasure hNonzero
    exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  refine ⟨hProba T hPos,?_,?_⟩
  · filter_upwards [(tendsto_order.mp (hUni.tendsto_at E)).1 0 hPos] with n hn
    exact hProba (R n) hn
  · have hCond := tendstoUniformly_conditionalEventProbability R T hPos (fun S : Set (I → ℕ) ↦ F ⁻¹' S) hUni
    have hEval (μ : Measure (Option (Option I) → Fin 1 → ℕ)) (S : Set (I → ℕ)) :
        ((cond μ E).map F).real S=μ.real (E∩F ⁻¹' S)/μ.real E :=
      cond_map_real_apply μ hE hF MeasurableSet.of_discrete
    change TendstoUniformly (fun n S ↦ ((cond (R n) E).map F).real S)
      (fun S ↦ ((cond T E).map F).real S) atTop
    simpa only [hEval] using hCond

end NHBandPoisson
