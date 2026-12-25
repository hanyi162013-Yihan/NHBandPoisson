module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak limits of all finite prefixes determine weak convergence in the
countable product topology, jointly with a common auxiliary observation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace NHBandPoisson

variable {X Y : Type*}

def readOrderedPrefix (m : ℕ) (p : X × (ℕ → Y)) : X × (Fin m → Y) :=
  (p.1, fun j ↦ p.2 j.val)

theorem continuous_readOrderedPrefix [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ) :
    Continuous (readOrderedPrefix (X := X) (Y := Y) m) :=
  continuous_fst.prodMk (continuous_pi fun j ↦ (continuous_apply j.val).comp continuous_snd)

private theorem exists_monotone_openPrefixes [TopologicalSpace X] [TopologicalSpace Y]
    {G : Set (X × (ℕ → Y))} (hG : IsOpen G) :
    ∃ U : (m : ℕ) → Set (X × (Fin m → Y)),
      (∀ m, IsOpen (U m)) ∧ Monotone (fun m ↦ readOrderedPrefix m ⁻¹' U m) ∧
        (⋃ m, readOrderedPrefix m ⁻¹' U m) = G := by
  let admissible (m : ℕ) := {U : Set (X × (Fin m → Y)) // IsOpen U ∧ readOrderedPrefix m ⁻¹' U ⊆ G}
  let U (m : ℕ) : Set (X × (Fin m → Y)) := ⋃ V : admissible m, V.val
  have hU (m : ℕ) : IsOpen (U m) := isOpen_iUnion fun V ↦ V.property.1
  have hSub (m : ℕ) : readOrderedPrefix m ⁻¹' U m ⊆ G := by
    intro p hp
    obtain ⟨V, hV⟩ := mem_iUnion.mp hp
    exact V.property.2 hV
  refine ⟨U, hU, ?_, Subset.antisymm (iUnion_subset hSub) ?_⟩
  · intro m n hmn p hp
    obtain ⟨V, hV⟩ := mem_iUnion.mp hp
    let restrict (q : X × (Fin n → Y)) : X × (Fin m → Y) := (q.1, fun i ↦ q.2 (Fin.castLE hmn i))
    have hRestrict : Continuous restrict :=
      continuous_fst.prodMk (continuous_pi fun i ↦ (continuous_apply (Fin.castLE hmn i)).comp continuous_snd)
    let V' : admissible n := ⟨restrict ⁻¹' V.val, V.property.1.preimage hRestrict, fun _ h ↦ V.property.2 h⟩
    exact mem_iUnion.mpr ⟨V', hV⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨A, B, hA, hB, hx, hy, hAB⟩ := isOpen_prod_iff.mp hG x y hp
    obtain ⟨I, S, hS, hSB⟩ := isOpen_pi_iff.mp hB y hy
    let m := I.sup id + 1
    let j (i : I) : Fin m :=
      ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    let V := Prod.fst ⁻¹' A ∩ ⋂ i : I, (fun p : X × (Fin m → Y) ↦ p.2 (j i)) ⁻¹' S i.val
    have hV : IsOpen V := (hA.preimage continuous_fst).inter (isOpen_iInter_of_finite fun i ↦
      (hS i i.property).1.preimage ((continuous_apply (j i)).comp continuous_snd))
    have hSubV : readOrderedPrefix m ⁻¹' V ⊆ G := by
      intro p hp
      apply hAB
      refine ⟨hp.1, hSB ?_⟩
      intro i hi
      exact mem_iInter.mp hp.2 ⟨i, hi⟩
    let V' : admissible m := ⟨V, hV, hSubV⟩
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨V', hx, ?_⟩⟩
    exact mem_iInter.mpr fun i ↦ (hS i i.property).2

theorem tendsto_probabilityMeasure_of_orderedPrefixes
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [BorelSpace (X × (ℕ → Y))] [∀ m, BorelSpace (X × (Fin m → Y))]
    (P : ℕ → ProbabilityMeasure (X × (ℕ → Y))) (Q : ProbabilityMeasure (X × (ℕ → Y)))
    (h : ∀ m, Tendsto (fun n ↦ (P n).map (readOrderedPrefix m)) atTop (𝓝 (Q.map (readOrderedPrefix m)))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  obtain ⟨U, hU, hMono, hUnion⟩ := exists_monotone_openPrefixes hG
  rw [← hUnion, hMono.measure_iUnion]
  apply iSup_le
  intro m
  have hMeas := (continuous_readOrderedPrefix (X := X) (Y := Y) m).measurable
  let : PseudoMetricSpace (X × (Fin m → Y)) := pseudoMetrizableSpacePseudoMetric _
  have hLe := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h m) (hU m)
  simp_rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hMeas (hU m).measurableSet] at hLe
  apply hLe.trans
  have hV : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (P n : Measure _)
      (readOrderedPrefix m ⁻¹' U m)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ zero_le)
  have hW : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ (P n : Measure _)
      (⋃ m, readOrderedPrefix m ⁻¹' U m)) :=
    isCoboundedUnder_ge_of_le (x := 1) atTop (fun _ ↦ prob_le_one)
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono (subset_iUnion
    (fun m ↦ readOrderedPrefix m ⁻¹' U m) m)) hV hW

end NHBandPoisson
