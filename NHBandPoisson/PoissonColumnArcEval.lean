module

public import NHBandPoisson.PoissonColumnArc

/-! Equation (6.9). An interior block of the arc sees exactly its
ambient neighbors. At either end, select the two blocks of the arc
from the ambient window and ignore any extra neighboring block. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W L n : ℕ} {Q : Fin L → Fin L → Prop}

/-- At an interior block the full ambient window can be read inside
the arc. The indexing map preserves both the block and the site. -/
theorem poisson_arc_target (A : RevisedCoreArc Q n) (W : ℕ) (k : Fin n)
    (hk : ¬ revisedCoreEnd k) :
    ∃ r : PoissonArcIndex W Q (A.block k) ↪ RevisedCoreIndex W k,
      ∀ i, A.site W (r i).val = i.val := by
  have hx (i : PoissonArcIndex W Q (A.block k)) :
      ∃ j : RevisedCoreIndex W k, A.site W j.val = i.val := by
    obtain ⟨j,hj,he⟩ := A.interior k hk _ i.property
    exact ⟨⟨(j,i.val.2),hj⟩,Prod.ext he rfl⟩
  choose g hg using hx
  refine ⟨⟨g,?_⟩,hg⟩
  intro i j hij
  apply Subtype.ext
  rw [← hg i,← hg j,hij]

def poissonArcEndPair (A : RevisedCoreArc Q n) (W : ℕ) (hn : 2 ≤ n) (t : Fin 2) :
    Site W 2 ↪ PoissonArcIndex W Q (A.block (revisedCoreEndBlock hn t)) where
  toFun i := ⟨A.site W (revisedCorePair W hn t i),
    A.bond _ _ ((revisedCorePair_range hn t _).mp ⟨i,rfl⟩)⟩
  inj' := fun _ _ h ↦ (revisedCorePair W hn t).injective
    ((A.site W).injective (congrArg Subtype.val h))

set_option maxHeartbeats 760000 in
theorem poisson_arc_evaluate [DecidableRel Q] (A : RevisedCoreArc Q n) (hw : 0 < W)
    (hn : 2 ≤ n) (k : Fin n) (hk : ¬ revisedCoreEnd k) (w : ℂ) (ε B : ℝ)
    (h : ∀ t, RevisedCoreEvaluation (openMatrixLaw W n) W (revisedCoreEndMap hn k w t) ε B) :
    PoissonArcEvaluation A W hn k w ε B := by
  obtain ⟨r,hr⟩ := poisson_arc_target A W k hk
  let c := poissonArcEndPair A W hn
  let T (t : Fin 2) := revisedCoreEndMap (W:=W) hn k w t ∘ A.pull
  have hS (i : Fin n) (hi : ¬ revisedCoreEnd i) : A.block i ∈ poissonArcInterior A :=
    ⟨i,hi,rfl⟩
  have ht (t : Fin 2) : RevisedCoreUsesRows (poissonArcInterior A) (T t) :=
    A.uses hS (revisedCoreEndMap_uses hn k w t)
  have hp := A.preserving W
  refine ⟨fun X ↦ revisedCorePad r (c 0) (T 0 X), fun X ↦ revisedCorePad r (c 1) (T 1 X),
    fun X Y hXY ↦ congrArg _ (ht 0 X Y hXY), fun X Y hXY ↦ congrArg _ (ht 1 X Y hXY),
    ((h 0).comp hp).pad r (c 0), ((h 1).comp hp).pad r (c 1), ?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_revisedCoreEndMap_eq hw hn k w),
    A.ae_pull_eq W w] with X hX he
  intro v hv
  have hsol := hX (v ∘ A.site W) (fun i hi ↦
    (he i hi v).trans (hv (A.site W i) (hS i.1 hi)))
  apply PiLp.ext
  intro i
  rw [PiLp.add_apply,poissonArcWindow,poissonArcWindow,poissonArcWindow,
    revisedCorePad_apply,revisedCorePad_apply]
  change v i.val = _
  rw [← hr i]
  exact congrArg (fun y ↦ y (r i)) hsol

end NHBandPoisson
