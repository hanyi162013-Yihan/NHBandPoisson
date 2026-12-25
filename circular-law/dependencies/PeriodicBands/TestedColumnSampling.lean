module

public import PeriodicBands.OffSquareDecomposition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

/-! # The original tested and outside column arrays have their exact product law -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def untestedColumnEmbedding {w m : ℕ} (c : Fin m ↪o Fin w) : Fin (w - m) ↪o Fin w :=
  orderedComplementEmbedding (testedColumnSupport c) (testedColumnSupport_card c)

def testedColumnPartition {w m : ℕ} (c : Fin m ↪o Fin w) : (Fin (w - m) ⊕ Fin m) ≃ Fin w :=
  (Equiv.sumComm _ _).trans (orderedRowPartitionEquiv (testedColumnSupport c) (testedColumnSupport_card c))

theorem testedColumnPartition_inl {w m : ℕ} (c : Fin m ↪o Fin w) (j : Fin (w - m)) :
    testedColumnPartition c (Sum.inl j) = untestedColumnEmbedding c j := rfl

theorem testedColumnPartition_inr {w m : ℕ} (c : Fin m ↪o Fin w) (j : Fin m) :
    testedColumnPartition c (Sum.inr j) = c j := by
  have hUnique : c = (testedColumnSupport c).orderEmbOfFin (testedColumnSupport_card c) :=
    Finset.orderEmbOfFin_unique' _ (fun i => by simp [testedColumnSupport])
  change (testedColumnSupport c).orderEmbOfFin (testedColumnSupport_card c) j = c j
  rw [← hUnique]

def splitTestedColumnRow {Ω : Type*} {w m : ℕ} (c : Fin m ↪o Fin w) (x : Fin w → Ω) :
    (Fin (w - m) → Ω) × (Fin m → Ω) := (fun j => x (untestedColumnEmbedding c j), fun j => x (c j))

def splitTestedColumns {Ω : Type*} {r w m : ℕ} (c : Fin m ↪o Fin w) (x : Fin r → Fin w → Ω) :
    (Fin r → Fin (w - m) → Ω) × (Fin r → Fin m → Ω) :=
  (fun i j => x i (untestedColumnEmbedding c j), fun i j => x i (c j))

theorem splitTestedColumnRow_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {w m : ℕ}
    (μ : Fin w → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)] (c : Fin m ↪o Fin w) :
    MeasurePreserving (splitTestedColumnRow (Ω := Ω) c) (Measure.pi μ)
      ((Measure.pi (fun j => μ (untestedColumnEmbedding c j))).prod (Measure.pi (fun j => μ (c j)))) := by
  let e := testedColumnPartition c
  have hReindex := (measurePreserving_piCongrLeft μ e).symm
  have hSeparate := measurePreserving_sumPiEquivProdPi (fun j => μ (e j))
  have h := hSeparate.comp hReindex
  dsimp only [e] at h
  simp only [testedColumnPartition_inl, testedColumnPartition_inr] at h
  convert h using 1
  funext x
  apply Prod.ext
  · funext j
    change x (untestedColumnEmbedding c j) = x (testedColumnPartition c (Sum.inl j))
    rw [testedColumnPartition_inl]
  · funext j
    change x (c j) = x (testedColumnPartition c (Sum.inr j))
    rw [testedColumnPartition_inr]

theorem splitTestedColumns_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {r w m : ℕ}
    (μ : Fin r → Fin w → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)] (c : Fin m ↪o Fin w) :
    MeasurePreserving (splitTestedColumns (Ω := Ω) (r := r) c)
      (Measure.pi (fun i => Measure.pi (μ i)))
      ((Measure.pi (fun i => Measure.pi (fun j => μ i (untestedColumnEmbedding c j)))).prod
        (Measure.pi (fun i => Measure.pi (fun j => μ i (c j))))) := by
  let μO := fun i : Fin r => Measure.pi (fun j => μ i (untestedColumnEmbedding c j))
  let μF := fun i : Fin r => Measure.pi (fun j => μ i (c j))
  have hPi := measurePreserving_pi (fun i => Measure.pi (μ i)) (fun i => (μO i).prod (μF i))
    (fun i => splitTestedColumnRow_measurePreserving (μ i) c)
  have hArrow := measurePreserving_arrowProdEquivProdArrow (Fin (w - m) → Ω) (Fin m → Ω) (Fin r) μO μF
  have h := hArrow.comp hPi
  exact h

end PeriodicBands
