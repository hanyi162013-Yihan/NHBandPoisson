module

public import NHBandPoisson.OpenBlockStepMoment

/-! Gaussian box laws and their block resolvent moments are invariant
under transposition. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def supportedBoxReverse (P : BoxEntrySupport W ℓ) (hP : ∀ i j, P (i,j) → P (j,i)) :
    SupportedBoxEntry P ≃ SupportedBoxEntry P where
  toFun x := ⟨(x.val.2,x.val.1),hP _ _ x.property⟩
  invFun x := ⟨(x.val.2,x.val.1),hP _ _ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem supportedBoxLaw_map_transpose (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hP : ∀ i j, P (i,j) → P (j,i)) :
    (supportedBoxLaw P).map Matrix.transpose=supportedBoxLaw P := by
  let e := (supportedBoxReverse P hP).toEmbedding
  let F (x : SupportedBoxEntry P → ℂ) := fun i ↦ x (e i)
  have hF := measurePreserving_pi_restrict_embedding e (entryLaw W)
  have hT : Measurable (Matrix.transpose : BandMatrix W ℓ → BandMatrix W ℓ) :=
    continuous_id.matrix_transpose.measurable
  have he : Matrix.transpose ∘ assembleSupportedBox P=assembleSupportedBox P ∘ F := by
    funext x i j
    change assembleSupportedBox P x j i=assembleSupportedBox P (F x) i j
    by_cases h : P (i,j)
    · rw [assembleSupportedBox,assembleSupportedBox,dite_eq_left h,dite_eq_left (hP _ _ h)]
      rfl
    · have h' : ¬P (j,i) := fun hp ↦ h (hP _ _ hp)
      rw [assembleSupportedBox,assembleSupportedBox,dite_eq_right h,dite_eq_right h']
  unfold supportedBoxLaw
  rw [Measure.map_map hT (continuous_assembleSupportedBox P).measurable,he,
    ← Measure.map_map (continuous_assembleSupportedBox P).measurable hF.measurable,hF.map_eq]

theorem openMatrixLaw_map_transpose (W ℓ : ℕ) : (openMatrixLaw W ℓ).map Matrix.transpose=openMatrixLaw W ℓ :=
  supportedBoxLaw_map_transpose (fun p ↦ OpenAdjacent p.1.1 p.2.1)
    (fun _ _ h ↦ openAdjacent_comm.mp h)

theorem matrixLaw_map_transpose (W ℓ : ℕ) : (matrixLaw W ℓ).map Matrix.transpose=matrixLaw W ℓ :=
  supportedBoxLaw_map_transpose (fun p ↦ Adjacent p.1.1 p.2.1)
    (fun _ _ h ↦ adjacent_symm h)

theorem shiftedBandMatrix_transpose (A : BandMatrix W ℓ) (z : ℂ) :
    shiftedBandMatrix Aᵀ z=(shiftedBandMatrix A z)ᵀ := by
  simp [shiftedBandMatrix,Matrix.transpose_sub,Matrix.transpose_smul]

theorem boxResolventBlockMoment_swap_of_transpose (μ : Measure (BandMatrix W ℓ))
    (hμ : μ.map Matrix.transpose=μ) (a b : Fin ℓ) (z : ℂ) (p : ℝ) :
    boxResolventBlockMoment μ a b z p=boxResolventBlockMoment μ b a z p := by
  let F (A : BandMatrix W ℓ) := squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ a b)
  have hF : Measurable F := measurable_boxResolventBlockFactor W a b z p
  have he : MeasurePreserving Matrix.transpose μ μ := ⟨continuous_id.matrix_transpose.measurable,hμ⟩
  calc
    _ = ∫⁻ A, F Aᵀ ∂μ := (he.lintegral_comp hF).symm
    _ = _ := by
      apply lintegral_congr
      intro A
      unfold F
      rw [shiftedBandMatrix_transpose,← Matrix.transpose_nonsing_inv]
      change squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ b a)ᵀ =
        squareMassPower p (extractBlock (shiftedBandMatrix A z)⁻¹ b a)
      unfold squareMassPower
      rw [matrixSquareMass_transpose]

end NHBandPoisson
