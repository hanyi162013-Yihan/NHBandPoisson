module

public import PeriodicBands.BoundedBilinearMGF
public import PeriodicBands.SelectorCrossMatrix

/-! # A selector cross-term as a bilinear form in independent replicas

Choosing one of two independent copies separately at each coordinate preserves
the prescribed coordinate product law. This is an exact sampling identity,
including for laws with atoms.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def selectorReplicaSample {ι : Type*} (σ : ι → Bool) (z : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun i => if σ i then z.1 i else z.2 i

theorem selectorReplicaSample_measurePreserving {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (σ : ι → Bool) :
    MeasurePreserving (selectorReplicaSample σ) ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hSplit := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ μ
  have hSelect (i : ι) : MeasurePreserving (fun z : ℝ × ℝ => if σ i then z.1 else z.2)
      ((μ i).prod (μ i)) (μ i) := by
    cases σ i
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hPi := measurePreserving_pi (fun i => (μ i).prod (μ i)) μ hSelect
  exact hPi.comp hSplit.symm

theorem selector_cross_replica_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (σ : ι → Bool) (z : (ι → ℝ) × (ι → ℝ)) :
    selectorCrossSum (fun i j => H i j * selectorReplicaSample σ z i * selectorReplicaSample σ z j) σ =
      matrixBilinear (selectorCrossMatrix H σ) z.1 z.2 := by
  simp only [selectorCrossSum, matrixBilinear, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [selectorCrossMatrix_apply]
  cases hi : σ i <;> cases hj : σ j <;>
    simp [selectorReplicaSample, hi, hj, EllipticLaw.bernoulliBit] <;> ring

end PeriodicBands
