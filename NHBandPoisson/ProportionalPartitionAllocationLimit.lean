module

public import NHBandPoisson.ProportionalPartitionBorelCountLimit
public import NHBandPoisson.ProportionalPoissonAllocation

/-! Conditional on a fixed number of unfolded periodic eigenvalues in
a bounded Borel window of positive area, the vector of actual subpath
counts has a multinomial limit. Both parent counts agree with the
subpath total in this limit. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

def singleWindowPartitionCounts (k : I → ℕ) : Option (Option I) → Fin 1 → ℕ :=
  withSummedParentCounts (fun i _ ↦ k i)

def singleWindowPartitionCountLaw (Q : Measure (Option (Option I) → PlanarVagueMeasure)) (B : Set ℂ) :
    Measure (Option (Option I) → Fin 1 → ℕ) :=
  Q.map (familyWindowCountVector (fun _ : Fin 1 ↦ B))

theorem proportionalRingOpenSingleWindowCountLaw_eq_poissonAllocation
    (p : I → Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B=
      (poissonCountVectorLaw (fun i ↦ (p i:ℝ).toNNReal*(volume B).toNNReal)).map singleWindowPartitionCounts := by
  let U (_ : Fin 1) := B
  let Q := (independentProportionalPlanarPoissonLaw p : Measure (I → PlanarVagueMeasure))
  let R := familyWindowCountVector (K:=I) U
  have hR := measurable_familyWindowCountVector (K:=I) U (fun _ ↦ hB)
  change (proportionalRingOpenPartitionPoissonLaw p :
    Measure (Option (Option I) → PlanarVagueMeasure)).map (familyWindowCountVector U)=_
  rw [map_proportionalRingOpenPartitionPoissonLaw_familyWindowCountVector p U (fun _ ↦ hB) (fun _ ↦ hBb),
    ← map_independentProportionalPlanarPoissonLaw_familyWindowCountVector p U (fun _ ↦ hB)]
  let E (v : I → Fin 1 → ℕ) (i : I) := v i 0
  have hE : Measurable E := Measurable.of_discrete
  have hF : Measurable (singleWindowPartitionCounts (I:=I)) := Measurable.of_discrete
  have he : withSummedParentCounts = singleWindowPartitionCounts ∘ E := by
    funext v
    have hv : v = fun i (_ : Fin 1) ↦ E v i := by
      funext i j
      obtain rfl : j=0 := Subsingleton.elim _ _
      rfl
    exact congrArg withSummedParentCounts hv
  change (Q.map R).map withSummedParentCounts=_
  rw [he,← Measure.map_map hF hE,Measure.map_map hE hR]
  exact congrArg (fun μ : Measure (I → ℕ) ↦ μ.map singleWindowPartitionCounts)
    (map_independentProportionalPlanarPoissonLaw_planarVagueWindowCounts p hB hBb)

theorem proportionalRingOpenSingleWindowCountLaw_real_singleton
    (p : I → Ioi (0:ℝ)) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (k : I → ℕ) :
    (singleWindowPartitionCountLaw (proportionalRingOpenPartitionPoissonLaw p) B).real
      {singleWindowPartitionCounts k}=
        (poissonCountVectorLaw (fun i ↦ (p i:ℝ).toNNReal*(volume B).toNNReal)).real {k} := by
  have hInject : Function.Injective (singleWindowPartitionCounts (I:=I)) :=
    fun _ _ h ↦ funext fun i ↦ congrFun (congrFun h (some (some i))) 0
  have hPre : singleWindowPartitionCounts ⁻¹' {singleWindowPartitionCounts k}={k} := by
    ext j
    simp only [mem_preimage,mem_singleton_iff,hInject.eq_iff]
  rw [proportionalRingOpenSingleWindowCountLaw_eq_poissonAllocation p hB hBb,measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),hPre]
  rfl

theorem map_proportionalRingOpenSingleWindowCountLaw_periodicParent
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B).map
        (fun v ↦ v (some none) 0)=
      poissonMeasure (volume B).toNNReal := by
  let U (_ : Fin 1) := B
  let R := familyWindowCountVector (K:=Option (Option I)) U
  let E (v : Option (Option I) → Fin 1 → ℕ) := v (some none) 0
  have hR := measurable_familyWindowCountVector (K:=Option (Option I)) U (fun _ ↦ hB)
  have hE : Measurable E := Measurable.of_discrete
  let Q := (independentProportionalPlanarPoissonLaw p : Measure (I → PlanarVagueMeasure))
  let F := duplicateParentSpectrum ∘ withSuperposedSpectrum (I:=I)
  have hF : Measurable F := (continuous_duplicateParentSpectrum.comp continuous_withSuperposedSpectrum).measurable
  have hCount := measurable_planarVagueWindowCount hB
  change (((Q.map F).map R).map E)=_
  rw [Measure.map_map hE hR,Measure.map_map (hE.comp hR) hF]
  change Q.map (planarVagueWindowCount B ∘ superpose)=_
  rw [← Measure.map_map hCount continuous_superpose.measurable]
  have hSum := congrArg (fun (μ : ProbabilityMeasure PlanarVagueMeasure) ↦ (μ : Measure PlanarVagueMeasure))
    (map_independentProportionalPlanarPoissonLaw_superpose p hp)
  change Q.map superpose=(unitPlanarPoissonLaw : Measure PlanarVagueMeasure) at hSum
  rw [hSum,map_unitPlanarPoissonLaw_planarVagueWindowCount hB hBb]

/-- Probability of the full allocation and matching parent counts,
conditioned on the periodic count being the indicated total. -/
def conditionalPartitionAllocation
    (Q : Measure (Option (Option I) → PlanarVagueMeasure)) (B : Set ℂ) (k : I → ℕ) : ℝ :=
  let R := singleWindowPartitionCountLaw Q B
  R.real {singleWindowPartitionCounts k} / R.real {v | v (some none) 0=∑ i,k i}

theorem conditionalPartitionAllocation_proportionalPoisson
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {B : Set ℂ}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (ha : 0<volume.real B) (k : I → ℕ) :
    conditionalPartitionAllocation (proportionalRingOpenPartitionPoissonLaw p) B k =
      multinomialAllocationWeight (fun i ↦ (p i:ℝ).toNNReal) k := by
  let R := singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B
  let E (v : Option (Option I) → Fin 1 → ℕ) := v (some none) 0
  have hE : Measurable E := Measurable.of_discrete
  have hd : R.real {v | v (some none) 0=∑ i,k i}=(poissonMeasure (volume B).toNNReal).real {∑ i,k i} := by
    change R.real (E ⁻¹' {∑ i,k i})=_
    rw [measureReal_def,← Measure.map_apply hE (measurableSet_singleton _),← measureReal_def,
      map_proportionalRingOpenSingleWindowCountLaw_periodicParent p hp hB hBb]
  change R.real {singleWindowPartitionCounts k} / R.real {v | v (some none) 0=∑ i,k i}=_
  have hn := proportionalRingOpenSingleWindowCountLaw_real_singleton p hB hBb k
  change R.real {singleWindowPartitionCounts k}=_ at hn
  rw [hn,hd]
  apply conditional_multinomialAllocationWeight
  · simpa only [Real.coe_toNNReal _ (p _).property.le] using hp
  · exact_mod_cast ha

universe u

def BulkProportionalPartitionAllocationLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (B : Set ℂ),MeasurableSet B → Bornology.IsBounded B → 0<volume.real B →
            ∀ k : I → ℕ,
              Tendsto (fun n ↦ conditionalPartitionAllocation
                (ringOpenPartitionJointLaw (W:=W n) (P n) (e n)
                  (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) B k)
                atTop (𝓝 (multinomialAllocationWeight (fun i ↦ (p i:ℝ).toNNReal) k))

theorem bulkProportionalPartitionAllocationLimit_of_count_limit
    (hCounts : BulkProportionalRingOpenPartitionBorelCountLimit.{u}) :
    BulkProportionalPartitionAllocationLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz B hB hBb ha k
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  let R n := singleWindowPartitionCountLaw (I:=I) (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)) B
  let Q := singleWindowPartitionCountLaw (I:=I) (proportionalRingOpenPartitionPoissonLaw p) B
  have hpSum := OpenPathPartition.sum_labeledLeafProportions L P e
    (fun n ↦ (by decide : 0<4).trans_le (hL n)) p hp
  have hUni : TendstoUniformly (fun n S ↦ (R n).real S) (fun S ↦ Q.real S) atTop :=
    hCounts δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz 1 (fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ hBb)
  let E := {v : Option (Option I) → Fin 1 → ℕ | v (some none) 0=∑ i,k i}
  have hD : Q.real E≠0 := by
    let F (v : Option (Option I) → Fin 1 → ℕ) := v (some none) 0
    have hF : Measurable F := Measurable.of_discrete
    change Q.real (F ⁻¹' {∑ i,k i})≠0
    rw [measureReal_def,← Measure.map_apply hF (measurableSet_singleton _),← measureReal_def,
      map_proportionalRingOpenSingleWindowCountLaw_periodicParent p hpSum hB hBb,poissonMeasure_real_singleton]
    have ha' : (0:ℝ)<((volume B).toNNReal:ℝ) := ha
    positivity
  have hRatio := (hUni.tendsto_at {singleWindowPartitionCounts k}).div (hUni.tendsto_at E) hD
  change Tendsto (fun n ↦ conditionalPartitionAllocation
    (ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)) B k) atTop
      (𝓝 (conditionalPartitionAllocation (proportionalRingOpenPartitionPoissonLaw p) B k)) at hRatio
  rwa [conditionalPartitionAllocation_proportionalPoisson p hpSum hB hBb ha] at hRatio

end NHBandPoisson
