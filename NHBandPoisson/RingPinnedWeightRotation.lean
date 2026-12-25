module

public import NHBandPoisson.RingBlockRotation
public import NHBandPoisson.PinnedWeightMean
public import NHBandPoisson.BoxSecondInverseMarkBoundedWidths

/-! The pinned weight mean is independent of the block label under
the periodic Gaussian law, almost everywhere in the spectral parameter. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem ae_pinnedWeightMean_ring_blockRotation_eq (hW : 0<W) (hℓ : 4≤ℓ)
    (i : Site W ℓ) (k : ℕ) (a : Fin ℓ) :
    letI : NeZero ℓ := ⟨by omega⟩
    pinnedWeightMean Adjacent (matrixLaw W ℓ) i k =ᵐ[(volume : Measure ℂ)]
      pinnedWeightMean Adjacent (matrixLaw W ℓ) (ringBlockRotation W a i) k := by
  letI : NeZero ℓ := ⟨by omega⟩
  let e := ringBlockRotation W a
  let μ := matrixLaw W ℓ
  have hT : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ μ :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_blockRotation W a⟩
  have hSym := ae_boxRowInverseWeightDensity_eq_of_reindex Adjacent hW (fun _ ↦ Or.inl rfl)
    μ i k e (fun p q ↦ adjacent_rotate_iff a p.1 q.1) hT
    (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ)
  have hPin (j : Site W ℓ) := ae_boxRowInverseWeightDensity_eq_pinnedWeightMean Adjacent μ hW
    (fun _ ↦ Or.inl rfl) j k (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ j)
  filter_upwards [(hPin i).symm.trans (hSym.trans (hPin (e i)))] with z hz
  exact (ENNReal.ofReal_eq_ofReal_iff (pinnedWeightMean_nonneg _ _ _ _ _)
    (pinnedWeightMean_nonneg _ _ _ _ _)).mp hz

theorem ae_pinnedWeightMean_ring_eq_zero_block (hW : 0<W) (hℓ : 4≤ℓ) (k : ℕ) :
    letI : NeZero ℓ := ⟨by omega⟩
    ∀ᵐ z : ℂ ∂volume, ∀ i : Site W ℓ,
      pinnedWeightMean Adjacent (matrixLaw W ℓ) i k z=
        pinnedWeightMean Adjacent (matrixLaw W ℓ) (0,i.2) k z := by
  letI : NeZero ℓ := ⟨by omega⟩
  refine eventually_all.mpr (fun i ↦ ?_)
  have h := ae_pinnedWeightMean_ring_blockRotation_eq hW hℓ ((0,i.2):Site W ℓ) k i.1
  have hi : ringBlockRotation W i.1 (0,i.2)=i := by
    obtain ⟨b,j⟩ := i
    simp [ringBlockRotation]
  rw [hi] at h
  exact h.symm

end NHBandPoisson
