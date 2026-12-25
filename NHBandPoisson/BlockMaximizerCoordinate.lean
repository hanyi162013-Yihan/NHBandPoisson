module

public import NHBandPoisson.PeriodicEigenlineBlockBarycenter

/-! The normalized location of the first block-mass maximizer is a
measurable eigenline observation even in the presence of ties. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace NHBandPoisson

variable {W L : ℕ}

def IsBlockMassMaximizer (f : Fin L→ℝ) (b : Fin L) : Prop := ∀ j,f j≤f b

def IsFirstBlockMassMaximizer (f : Fin L→ℝ) (b : Fin L) : Prop :=
  IsBlockMassMaximizer f b ∧ ∀ j,IsBlockMassMaximizer f j → b≤j

theorem exists_firstBlockMassMaximizer (hL : 0<L) (f : Fin L→ℝ) :
    ∃ b,IsFirstBlockMassMaximizer f b := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let S : Finset (Fin L) := Finset.univ.filter (IsBlockMassMaximizer f)
  obtain ⟨b,hb,hMax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hS : S.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,fun j ↦ hMax j (Finset.mem_univ j)⟩⟩
  refine ⟨S.min' hS,(Finset.mem_filter.mp (S.min'_mem hS)).2,?_⟩
  intro j hj
  exact S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)

theorem isFirstBlockMassMaximizer_unique {f : Fin L→ℝ} {a b : Fin L}
    (ha : IsFirstBlockMassMaximizer f a) (hb : IsFirstBlockMassMaximizer f b) : a=b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

def firstBlockMassMaximizerCoordinate (f : Fin L→ℝ) : ℝ :=
  ∑ b,if IsFirstBlockMassMaximizer f b then blockCoordinate b else 0

theorem firstBlockMassMaximizerCoordinate_eq {f : Fin L→ℝ} {b : Fin L}
    (hb : IsFirstBlockMassMaximizer f b) : firstBlockMassMaximizerCoordinate f=blockCoordinate b := by
  unfold firstBlockMassMaximizerCoordinate
  rw [Finset.sum_eq_single b,ite_eq_left hb]
  · intro j _ hj
    rw [ite_eq_right (fun h ↦ hj (isFirstBlockMassMaximizer_unique h hb))]
  · simp

theorem firstBlockMassMaximizerCoordinate_mem_unitInterval (f : Fin L→ℝ) :
    firstBlockMassMaximizerCoordinate f∈Icc (0:ℝ) 1 := by
  by_cases h : L=0
  · subst L
    simp [firstBlockMassMaximizerCoordinate]
  · obtain ⟨b,hb⟩ := exists_firstBlockMassMaximizer (Nat.pos_of_ne_zero h) f
    rw [firstBlockMassMaximizerCoordinate_eq hb]
    exact blockCoordinate_mem_unitInterval b

theorem measurable_firstBlockMassMaximizerCoordinate {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω→Fin L→ℝ} (hf : Measurable f) : Measurable (firstBlockMassMaximizerCoordinate ∘ f) := by
  have hM (b : Fin L) : MeasurableSet {x | IsBlockMassMaximizer (f x) b} := by
    unfold IsBlockMassMaximizer
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (hf.eval (a:=j)) (hf.eval (a:=b))
  have hF (b : Fin L) : MeasurableSet {x | IsFirstBlockMassMaximizer (f x) b} := by
    unfold IsFirstBlockMassMaximizer
    rw [Set.ofPred_and,Set.ofPred_forall]
    apply (hM b).inter
    apply MeasurableSet.iInter
    intro j
    by_cases h : b≤j
    · simp [h]
    · simp only [h,imp_false]
      exact (hM j).compl
  change Measurable (fun x ↦ ∑ b : Fin L,if IsFirstBlockMassMaximizer (f x) b then blockCoordinate b else 0)
  apply Finset.measurable_fun_sum
  intro b _
  exact measurable_const.ite (hF b) measurable_const

def orderedRightLineMaximizerCoordinate (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) : ℝ :=
  firstBlockMassMaximizerCoordinate (markedBlockMass (orderedRightLine A j))

theorem measurable_orderedRightLineMaximizerCoordinate (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ orderedRightLineMaximizerCoordinate A j) :=
  measurable_firstBlockMassMaximizerCoordinate
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp (measurable_orderedRightLine j))

theorem orderedRightLineMaximizerCoordinate_eq_of_lineProjector (hL : 0<L) {A : BandMatrix W L}
    {j : Fin (Fintype.card (Site W L))} {v : BandVector W L} (h : orderedRightLine A j=lineProjector v) :
    ∃ b,IsBlockMassMaximizer (blockMass v) b ∧ orderedRightLineMaximizerCoordinate A j=blockCoordinate b := by
  obtain ⟨b,hb⟩ := exists_firstBlockMassMaximizer hL (blockMass v)
  refine ⟨b,hb.1,?_⟩
  unfold orderedRightLineMaximizerCoordinate
  rw [h,show markedBlockMass (lineProjector v)=blockMass v from funext fun c ↦ markedBlockMass_lineProjector v c]
  exact firstBlockMassMaximizerCoordinate_eq hb

end NHBandPoisson
