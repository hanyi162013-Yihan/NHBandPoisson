module

public import PeriodicBands.GraphVolumeMinorBounds

/-! # Coordinate compression decreases actual graph volume

The compound minors of a coordinate compression inject into the compound
minors of the original matrix. All omitted terms are nonnegative.
-/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set Set.powersetCard
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def subsetsThroughEmbedding {k w q : ℕ} (r : Fin k ↪o Fin w) (s : powersetCard (Fin k) q) :
    powersetCard (Fin w) q := ofFinEmbEquiv ((ofFinEmbEquiv.symm s).trans r)

theorem subsetsThroughEmbedding_injective {k w q : ℕ} (r : Fin k ↪o Fin w) :
    Function.Injective (subsetsThroughEmbedding (q := q) r) := by
  intro s t h
  have hEmb := congrArg ofFinEmbEquiv.symm h
  simp only [subsetsThroughEmbedding, Equiv.symm_apply_apply] at hEmb
  apply ofFinEmbEquiv.symm.injective
  apply DFunLike.coe_injective
  funext i
  apply r.injective
  exact congrArg (fun e : Fin q ↪o Fin w => e i) hEmb

theorem compressed_minor_eq {k w q : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) (s t : powersetCard (Fin k) q) :
    minor q (A.submatrix r c) s t = minor q A (subsetsThroughEmbedding r s) (subsetsThroughEmbedding c t) := by
  simp only [minor, subsetsThroughEmbedding, Equiv.symm_apply_apply, Matrix.submatrix_submatrix]
  rfl

theorem nonnegative_sum_injective_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α → β) (he : Function.Injective e) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (e a)) ≤ ∑ b, f b := by
  classical
  exact Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun b _ _ => hf b)

theorem compressed_compound_energy_le {k w q : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) : compoundEnergyReal q (A.submatrix r c) ≤ compoundEnergyReal q A := by
  rw [compoundEnergyReal_eq_sum_normSq, compoundEnergyReal_eq_sum_normSq]
  simp only [compressed_minor_eq]
  calc
    _ ≤ ∑ s : powersetCard (Fin k) q, ∑ t : powersetCard (Fin w) q,
        Complex.normSq (minor q A (subsetsThroughEmbedding r s) t) := by
      apply Finset.sum_le_sum
      intro s _
      exact nonnegative_sum_injective_le _ (subsetsThroughEmbedding_injective c) _
        (fun _ => Complex.normSq_nonneg _)
    _ ≤ _ := nonnegative_sum_injective_le _ (subsetsThroughEmbedding_injective r) _
      (fun _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem coordinate_compression_graphEnergy_le {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) : gramEnergy (A.submatrix r c) ≤ gramEnergy A := by
  have hkw : k ≤ w := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r r.injective
  simp only [gramEnergy_eq_sum_compoundEnergyReal, Fintype.card_fin]
  calc
    _ ≤ ∑ q ∈ Finset.range (k + 1), compoundEnergyReal q A :=
      Finset.sum_le_sum (fun _ _ => compressed_compound_energy_le A r c)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkw))
      (fun _ _ _ => sq_nonneg _)

theorem coordinate_compression_graphLogVolume_le {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) : graphLogVolume (A.submatrix r c) ≤ graphLogVolume A := by
  have h := Real.log_le_log (gramEnergy_pos (A.submatrix r c)) (coordinate_compression_graphEnergy_le A r c)
  simp only [graphLogVolume_eq_half_log_gramEnergy]
  linarith

theorem coordinate_compression_gramVolume_le {k w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ)
    (r c : Fin k ↪o Fin w) : gramVolume (A.submatrix r c) ≤ gramVolume A :=
  Real.sqrt_le_sqrt (coordinate_compression_graphEnergy_le A r c)

end PeriodicBands
