module

public import NHBandPoisson.SharedBlockComplexGram
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! Recording which selected eigenline marks use the same block
identifies the zero cross-block entries of the Gaussian covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev BlockCoincidenceMatrix (I : Type*) := I → I → Bool

def blockCoincidence {I L : Type*} [DecidableEq L] (b : I → L) : BlockCoincidenceMatrix I :=
  fun j k ↦ decide (b j = b k)

theorem measurable_blockCoincidence {Ω I L : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq L] [MeasurableSpace L] [MeasurableEq L]
    {b : I → Ω → L} (hb : ∀ j, Measurable (b j)) :
    Measurable (fun x ↦ blockCoincidence (fun j ↦ b j x)) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro k
  have h : (fun x ↦ blockCoincidence (fun r ↦ b r x) j k) =
      fun x ↦ if b j x = b k x then true else false := by
    funext x
    by_cases hEq : b j x = b k x <;> simp [blockCoincidence, hEq]
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun (hb j) (hb k)) measurable_const measurable_const

variable {I : Type*} [Fintype I] [DecidableEq I]

def compatibleBlockCoincidenceCovariance (I : Type*) [Fintype I] [DecidableEq I] :
    Set (BlockCoincidenceMatrix I × GaussianCovarianceCone (I × Fin 2)) :=
  {x | ∀ j k : I × Fin 2, x.1 j.1 k.1 = false → x.2.val j k = 0}

theorem isClosed_compatibleBlockCoincidenceCovariance :
    IsClosed (compatibleBlockCoincidenceCovariance I) := by
  let Y := BlockCoincidenceMatrix I × GaussianCovarianceCone (I × Fin 2)
  change IsClosed {x : Y | ∀ j k : I × Fin 2, x.1 j.1 k.1 = false → x.2.val j k = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  have hCoin : Continuous (fun x : Y ↦ x.1 j.1 k.1) :=
    (continuous_apply k.1).comp ((continuous_apply j.1).comp continuous_fst)
  have hVal : Continuous (Subtype.val : GaussianCovarianceCone (I × Fin 2) → Matrix (I × Fin 2) (I × Fin 2) ℝ) :=
    continuous_subtype_val
  have hEntry : Continuous (fun x : Y ↦ x.2.val j k) :=
    ((continuous_apply k).comp ((continuous_apply j).comp hVal)).comp continuous_snd
  have hF : IsClopen {x : Y | x.1 j.1 k.1 = false} := (isClopen_discrete ({false} : Set Bool)).preimage hCoin
  have hZ : IsClosed {x : Y | x.2.val j k = 0} := isClosed_eq hEntry continuous_const
  have hSet : {x : Y | x.1 j.1 k.1 = false → x.2.val j k = 0} =
      ({x : Y | x.1 j.1 k.1 = false}ᶜ ∪ {x : Y | x.2.val j k = 0}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [hSet]
  exact hF.compl.1.union hZ

theorem blockCoincidence_covariance_mem_compatible {n L : ℕ}
    (b : I → Fin L) (a : I → Fin (n + 2) → ℂ) :
    (blockCoincidence b, complexProjectionCovarianceCone (1 / 2) (directionsSupportedOnSelectedBlocks b a)) ∈
      compatibleBlockCoincidenceCovariance I := by
  intro p q h
  have hNe : b p.1 ≠ b q.1 := by simpa [blockCoincidence] using h
  change complexProjectionRealCovariance (1 / 2) (directionsSupportedOnSelectedBlocks b a) p q = 0
  rw [complexProjectionRealCovariance_eq_complexGram]
  simp [realCovarianceOfComplexGram, complexProjectionGram_directionsSupportedOnSelectedBlocks, hNe]

end NHBandPoisson
