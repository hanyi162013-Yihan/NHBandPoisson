module

public import NHBandPoisson.RevisedCoreColumnEvents

/-! The source row paired against its inverse column is one, so the
restriction of the inverse column to the row support has positive norm. -/

@[expose] public noncomputable section

open scoped Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem revisedCore_source_window_pos (T : BandMatrix W n) (i : Site W n)
    (hd : T.det ≠ 0) (hs : ∀ j, ¬ OpenAdjacent i.1 j.1 → T i j = 0) :
    0 < ‖revisedCoreInverseWindow i i.1 T‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hz : (T * T⁻¹) i i = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hji : OpenAdjacent i.1 j.1
    · have he : T⁻¹ j i = 0 :=
        congrArg (fun v : EuclideanSpace ℂ (RevisedCoreIndex W i.1) ↦ v ⟨j,hji⟩) h
      rw [he,mul_zero]
    · rw [hs j hji,zero_mul]
  rw [Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hd),Matrix.one_apply_eq] at hz
  exact one_ne_zero hz

end NHBandPoisson
