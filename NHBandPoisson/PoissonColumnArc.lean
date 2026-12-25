module

public import NHBandPoisson.PoissonColumnAllEvaluation
public import NHBandPoisson.RevisedCoreExponentialLeaf
public import NHBandPoisson.PoissonDirectionConditional

/-! Section 6.2, Step 3. An ambient window is read on the actual
graph, also at the first or last block of the ordinary path. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}


abbrev PoissonArcIndex (W : ℕ) (Q : Fin L → Fin L → Prop) (a : Fin L) :=
  {j : Site W L // Q a j.1}

def poissonArcWindow (Q : Fin L → Fin L → Prop) [DecidableRel Q] (a : Fin L)
    (v : BandVector W L) : EuclideanSpace ℂ (PoissonArcIndex W Q a) :=
  WithLp.toLp 2 (fun j ↦ v j.val)

/-- The directional estimate for operators supported on all rows
outside a single block, with an exponentially small tolerance. -/
def PoissonArcActions (μ : Measure (BandMatrix W L)) (Q : Fin L → Fin L → Prop)
    [DecidableRel Q] (w : ℂ) (ε B : ℝ) : Prop :=
  ∀ (i : Site W L) (a : Fin L) {I : Type} [Fintype I]
    (A : BandMatrix W L → Matrix I (PoissonArcIndex W Q a) ℂ),
    RevisedCoreTail μ W A ε B → RevisedCoreUsesRows {a}ᶜ A →
    let V := fun X ↦ poissonArcWindow Q a (revisedCoreColumn X w i)
    RevisedCoreSmall μ ε (4*B) (fun X ↦ (A X).toEuclideanLin (V X)) (fun X ↦ ‖V X‖)

variable {Q : Fin L → Fin L → Prop}

def poissonArcInterior (A : RevisedCoreArc Q n) : Set (Fin L) :=
  {a | ∃ j, ¬ revisedCoreEnd j ∧ A.block j = a}

abbrev PoissonArcMap (W : ℕ) (Q : Fin L → Fin L → Prop) (a k : Fin L) :=
  Matrix (PoissonArcIndex W Q k) (PoissonArcIndex W Q a) ℂ

/-- Evaluation from the two ambient endpoint windows, using only
the rows strictly inside the arc. -/
def PoissonArcEvaluation [DecidableRel Q] (A : RevisedCoreArc Q n)
    (W : ℕ) (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (ε B : ℝ) : Prop :=
  let μ := revisedCoreAmbientLaw W Q
  let a := A.block (revisedCoreEndBlock hn 0)
  let b := A.block (revisedCoreEndBlock hn 1)
  let S := poissonArcInterior A
  ∃ (U : BandMatrix W L → PoissonArcMap W Q a (A.block k))
    (D : BandMatrix W L → PoissonArcMap W Q b (A.block k)),
    RevisedCoreUsesRows S U ∧ RevisedCoreUsesRows S D ∧
    RevisedCoreEvaluation μ W U ε B ∧ RevisedCoreEvaluation μ W D ε B ∧
    ∀ᵐ X ∂μ, ∀ v : BandVector W L,
      (∀ i : Site W L, i.1∈S → (shiftedBandMatrix X w *ᵥ v) i = 0) →
      poissonArcWindow Q (A.block k) v =
        (U X).toEuclideanLin (poissonArcWindow Q a v) +
        (D X).toEuclideanLin (poissonArcWindow Q b v)

end NHBandPoisson
