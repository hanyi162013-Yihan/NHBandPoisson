module

public import NHBandPoisson.HaarProductSharedBlockProjection

/-! Extending each direction by zero outside its block represents all
projection numerators in one Gaussian array. The Gram entries between
different blocks vanish. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
variable {n L : ℕ}

def flattenGaussianBlockArray (x : Fin L → Fin (n + 2) → ℂ) : Fin L × Fin (n + 2) → ℂ :=
  fun p ↦ x p.1 p.2

theorem measurePreserving_flattenGaussianBlockArray (n L : ℕ) :
    MeasurePreserving (flattenGaussianBlockArray (n := n) (L := L)) (gaussianBlockArrayLaw n L)
      (Measure.pi (fun _ : Fin L × Fin (n + 2) ↦ circularGaussian (1 / 2))) := by
  let e := (Equiv.sigmaEquivProd (Fin L) (Fin (n + 2))).symm
  exact (measurePreserving_entryGroups e (circularGaussian (1 / 2))).symm (entryGroupsMeasurableEquiv e)

def directionsSupportedOnSelectedBlocks
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) : I → Fin L × Fin (n + 2) → ℂ :=
  fun j p ↦ if p.1 = b j then a j p.2 else 0

theorem measurable_directionsSupportedOnSelectedBlocks {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → I → Fin L} (hb : Measurable b) {a : Ω → I → Fin (n + 2) → ℂ} (ha : Measurable a) :
    Measurable (fun x ↦ directionsSupportedOnSelectedBlocks (b x) (a x)) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro p
  have hp : MeasurableSet {x | p.1 = b x j} := measurableSet_eq_fun measurable_const ((measurable_pi_apply j).comp hb)
  exact Measurable.ite hp ((measurable_pi_apply p.2).comp ((measurable_pi_apply j).comp ha)) measurable_const

theorem directionLengthSq_directionsSupportedOnSelectedBlocks
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (j : I) :
    directionLengthSq (directionsSupportedOnSelectedBlocks b a j) = directionLengthSq (a j) := by
  unfold directionLengthSq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (b j)]
  · simp [directionsSupportedOnSelectedBlocks]
  · intro k _ hk
    simp [directionsSupportedOnSelectedBlocks, hk]
  · simp

theorem complexProjectionFamily_directionsSupportedOnSelectedBlocks
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (x : Fin L → Fin (n + 2) → ℂ) (j : I) :
    complexProjectionFamily (directionsSupportedOnSelectedBlocks b a) (flattenGaussianBlockArray x) j =
      complexProjectionFamily a (x (b j)) j := by
  unfold complexProjectionFamily
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (b j)]
  · simp [directionsSupportedOnSelectedBlocks, flattenGaussianBlockArray]
  · intro k _ hk
    simp [directionsSupportedOnSelectedBlocks, hk]
  · simp

theorem complexProjectionGram_directionsSupportedOnSelectedBlocks
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) (j k : I) :
    complexProjectionGram (directionsSupportedOnSelectedBlocks b a) j k =
      if b j = b k then complexProjectionGram a j k else 0 := by
  change complexProjectionFamily (directionsSupportedOnSelectedBlocks b a)
    (flattenGaussianBlockArray (fun c i ↦ if c = b k then a k i else 0)) j = _
  rw [complexProjectionFamily_directionsSupportedOnSelectedBlocks]
  by_cases h : b j = b k
  · simp [h, complexProjectionFamily, complexProjectionGram]
  · simp [h, complexProjectionFamily]

end NHBandPoisson
