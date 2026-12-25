module

public import NHBandPoisson.OpenKernelProjectiveWeight
public import NHBandPoisson.OpenKernelRetainedRegression

/-! Identify the actual fixed-parameter density with its Gram expression. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem directionLengthSq_fixedKernelPinnedVector (i : Site W ℓ) (x : DeletedSite i → ℂ) :
    directionLengthSq (fixedKernelPinnedVector i x) = 1 + ∑ j, ‖x j‖^2 := by
  unfold directionLengthSq
  rw [sum_split_pinned _ i]
  simp [add_comm]

theorem ae_openShiftedBandMatrix_off_support (z : ℂ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, ∀ r j, ¬ OpenAdjacent r.1 j.1 → shiftedBandMatrix A z r j = 0 := by
  rw [openMatrixLaw, (measurableEmbedding_assembleOpen W ℓ).ae_map_iff]
  apply ae_of_all
  intro A r j h
  have he : r ≠ j := fun e ↦ h (Or.inl (congrArg Prod.fst e))
  simp [shiftedBandMatrix,assembleOpen,h,he]

theorem openKernelInput_lengthSq_pos_of_coords (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) (b : Fin ℓ) (a : Fin W) :
    0 < ∑ j, ‖openKernelInput v b j‖^2 := by
  have h : 0 < ‖openKernelInput v b (b,a)‖^2 := by
    have hbb : OpenAdjacent b ((b,a) : Site W ℓ).1 := Or.inl rfl
    rw [openKernelInput, ite_eq_left hbb]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hv (b,a)))
  exact h.trans_le (Finset.single_le_sum (f := fun j : Site W ℓ ↦ ‖openKernelInput v b j‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (b,a)))

noncomputable def openKernelMinorWeight (z : ℂ) (i : Site W ℓ) (v : BandVector W ℓ) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (‖(principalMinor (openKernelFullResidual v (shiftedBandMatrix A z)) i).det‖^2)
    ∂openMatrixLaw W ℓ

theorem openKernelGramWeight_eq_pinnedMinor (z : ℂ) (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (hx : ∀ r, x r ≠ 0) :
    openKernelGramWeight z i (fixedKernelPinnedVector i x) =
      ENNReal.ofReal (directionLengthSq (fixedKernelPinnedVector i x)) *
        openKernelMinorWeight z i (fixedKernelPinnedVector i x) := by
  let v := fixedKernelPinnedVector i x
  let f (A : BandMatrix W ℓ) :=
    ENNReal.ofReal (‖(principalMinor (openKernelFullResidual v (shiftedBandMatrix A z)) i).det‖^2)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((((continuous_openKernelFullResidual v).comp
      (continuous_shiftedBandMatrix z)).matrix_submatrix Subtype.val Subtype.val).matrix_det.norm.pow 2).measurable
  change (∫⁻ A, ENNReal.ofReal (openKernelRetainedGram z i v A) ∂openMatrixLaw W ℓ) =
    ENNReal.ofReal (directionLengthSq v) * ∫⁻ A, f A ∂openMatrixLaw W ℓ
  rw [← lintegral_const_mul _ hf]
  apply lintegral_congr_ae
  filter_upwards [ae_openShiftedBandMatrix_off_support (W := W) (ℓ := ℓ) z] with A hA
  let R := openKernelFullResidual v (shiftedBandMatrix A z)
  let C := R.submatrix (Subtype.val : DeletedSite i → Site W ℓ) id
  have hv : ∀ j, v j ≠ 0 := by
    intro j
    by_cases h : j = i
    · subst j
      simp [v]
    · change fixedKernelPinnedVector i x (⟨j,h⟩ : DeletedSite i).val ≠ 0
      rw [fixedKernelPinnedVector_retained]
      exact hx ⟨j,h⟩
  have hR : R *ᵥ v = 0 := openKernelFullResidual_mulVec_eq_zero v (shiftedBandMatrix A z) hA
    (fun b ↦ openKernelInput_lengthSq_pos_of_coords v hv b i.2)
  have hC : C *ᵥ v = 0 := by
    funext r
    exact congrFun hR r.val
  have h := congrArg Complex.re (det_gram_eq_pinnedMinor C v (fixedKernelPinnedVector_pin i x) hC)
  change openKernelRetainedGram z i v A =
    (‖(principalMinor R i).det‖^2 * directionLengthSq v) at h
  rw [h, ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_comm _ _

theorem openKernelProjectiveWeight_eq_pinnedMinor (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ r, x r ≠ 0) :
    openKernelProjectiveWeight z i (fixedKernelPinnedVector i x) =
      ENNReal.ofReal ((1 + ∑ j, ‖x j‖^2)^(Fintype.card (DeletedSite i)+1)) *
        (openKernelRawActionDensity z i (fixedKernelPinnedVector i x) *
          openKernelMinorWeight z i (fixedKernelPinnedVector i x)) := by
  unfold openKernelProjectiveWeight
  rw [openKernelGramWeight_eq_pinnedMinor z i x hx, directionLengthSq_fixedKernelPinnedVector,
    show (1 + ∑ j, ‖x j‖^2)^(Fintype.card (DeletedSite i)+1) =
        (1 + ∑ j, ‖x j‖^2)^Fintype.card (DeletedSite i) * (1 + ∑ j, ‖x j‖^2) from pow_succ _ _,
    ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
  ac_rfl

end NHBandPoisson
