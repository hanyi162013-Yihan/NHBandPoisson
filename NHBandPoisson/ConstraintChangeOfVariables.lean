module

public import NHBandPoisson.ChartJacobian
public import NHBandPoisson.DiagonalDensity

/-! Change of variables from diagonal entries to a fixed vector's row action. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Complete the diagonal to achieve the prescribed action s on v. -/
noncomputable def completeDiagonal (O : BandMatrix W ℓ) (v s : BandVector W ℓ) : BandVector W ℓ :=
  fun j ↦ (s j - (O *ᵥ v) j) / v j

theorem continuous_completeDiagonal (O : BandMatrix W ℓ) (v : BandVector W ℓ) :
    Continuous (completeDiagonal O v) := by
  refine continuous_pi fun j ↦ ?_
  have h : Continuous (fun s : BandVector W ℓ ↦ s j) := continuous_apply j
  exact (h.sub continuous_const).div_const (v j)

/-- For a given off-diagonal matrix the row action determines its diagonal. -/
theorem completeDiagonal_mulVec (O : BandMatrix W ℓ) (v s : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) :
    (O + Matrix.diagonal (completeDiagonal O v s)) *ᵥ v = s := by
  funext j
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, completeDiagonal,
    div_mul_cancel₀ _ (hv j)]
  ring

theorem completeDiagonal_mulVec_rightInverse (O : BandMatrix W ℓ) (v d : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) :
    completeDiagonal O v ((O + Matrix.diagonal d) *ᵥ v) = d := by
  funext j
  simp only [completeDiagonal, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (hv j)]

private theorem hasFDerivAt_completeDiagonal (O : BandMatrix W ℓ) (v s : BandVector W ℓ) :
    HasFDerivAt (completeDiagonal O v) (coordinateScaleReal (fun j ↦ (v j)⁻¹)) s := by
  let L := coordinateScaleReal (fun j ↦ (v j)⁻¹)
  have h := L.hasFDerivAt (x := s)
  convert h.add_const (completeDiagonal O v 0) using 1
  funext u j
  change (u j - (O *ᵥ v) j) / v j =
    ((Matrix.diagonal (fun j ↦ (v j)⁻¹)) *ᵥ u) j + completeDiagonal O v 0 j
  rw [Matrix.mulVec_diagonal]
  simp only [completeDiagonal, Pi.zero_apply, zero_sub, div_eq_mul_inv]
  ring

theorem lintegral_diagonalLaw_action (hW : 0 < W) (O : BandMatrix W ℓ) (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) {F : BandVector W ℓ × BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ d, F ((O + Matrix.diagonal d) *ᵥ v, O + Matrix.diagonal d) ∂diagonalLaw W ℓ) =
      ∫⁻ s, ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹) *
        (diagonalDensity W ℓ (completeDiagonal O v s) *
          F (s, O + Matrix.diagonal (completeDiagonal O v s))) ∂(volume : Measure (BandVector W ℓ)) := by
  let T := completeDiagonal O v
  let L := coordinateScaleReal (fun j ↦ (v j)⁻¹)
  let M (d : BandVector W ℓ) := O + Matrix.diagonal d
  let G (d : BandVector W ℓ) := diagonalDensity W ℓ d * F (M d *ᵥ v, M d)
  have hM : Continuous M := continuous_const.add continuous_id.matrix_diagonal
  have hO : Measurable (fun d : BandVector W ℓ ↦ F (M d *ᵥ v, M d)) :=
    hF.comp (((hM.matrix_mulVec continuous_const).prodMk hM).measurable)
  have hsurj : Set.range T = Set.univ := Set.range_eq_univ.2 fun d ↦
    ⟨M d *ᵥ v, completeDiagonal_mulVec_rightInverse O v d hv⟩
  have hinj : Function.Injective T := by
    intro s t h
    have he := congrArg (fun d ↦ M d *ᵥ v) h
    simpa only [M, T, completeDiagonal_mulVec O v _ hv] using he
  rw [diagonalLaw_eq_withDensity hW]
  change (∫⁻ d, F (M d *ᵥ v, M d) ∂volume.withDensity (diagonalDensity W ℓ)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_diagonalDensity W ℓ) hO]
  change (∫⁻ d, G d ∂volume) = _
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (BandVector W ℓ)) (s := Set.univ) (f := T) (f' := fun _ ↦ L)
    MeasurableSet.univ (fun s _ ↦ (hasFDerivAt_completeDiagonal O v s).hasFDerivWithinAt)
    hinj.injOn G
  rw [Set.image_univ, hsurj, Measure.restrict_univ] at h
  rw [h]
  apply lintegral_congr
  intro s
  have hdet : |L.det| = ((∏ j, ‖v j‖ ^ 2)⁻¹) := by
    dsimp only [L]
    rw [det_coordinateScaleReal, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [norm_inv, inv_pow, Finset.prod_inv_distrib]
  change ENNReal.ofReal |L.det| * (diagonalDensity W ℓ (T s) * F (M (T s) *ᵥ v, M (T s))) = _
  rw [hdet, show M (T s) *ᵥ v = s from completeDiagonal_mulVec O v s hv]

theorem continuous_completeDiagonal_joint (v : BandVector W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ completeDiagonal p.1 v p.2) := by
  refine continuous_pi fun j ↦ ?_
  have h : Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ p.2 j) :=
    (continuous_apply j).comp continuous_snd
  have hO : Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ p.1 *ᵥ v) :=
    continuous_fst.matrix_mulVec continuous_const
  exact (h.sub ((continuous_apply j).comp hO)).div_const (v j)

/-- Matrix with off-diagonal entries O and prescribed action s on v. -/
noncomputable def matrixWithAction (O : BandMatrix W ℓ) (v s : BandVector W ℓ) : BandMatrix W ℓ :=
  O + Matrix.diagonal (completeDiagonal O v s)

theorem continuous_matrixWithAction_joint (v : BandVector W ℓ) :
    Continuous (fun p : BandMatrix W ℓ × BandVector W ℓ ↦ matrixWithAction p.1 v p.2) :=
  continuous_fst.add (continuous_completeDiagonal_joint v).matrix_diagonal

theorem lintegral_matrixLaw_diagonalAction (hW : 0 < W) (v : BandVector W ℓ)
    (hv : ∀ j, v j ≠ 0) {F : BandVector W ℓ × BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, F (A *ᵥ v, A) ∂matrixLaw W ℓ) =
      ∫⁻ s, ∫⁻ b, ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹) *
        (diagonalDensity W ℓ (completeDiagonal (assembleOffDiagonal b) v s) *
          F (s, matrixWithAction (assembleOffDiagonal b) v s)) ∂offDiagonalLaw W ℓ
        ∂(volume : Measure (BandVector W ℓ)) := by
  let O (b : OffDiagonalEntry W ℓ → ℂ) := assembleOffDiagonal b
  let J := ENNReal.ofReal ((∏ j, ‖v j‖ ^ 2)⁻¹)
  have hA : Measurable (fun A : BandMatrix W ℓ ↦ F (A *ᵥ v, A)) :=
    hF.comp ((continuous_id.matrix_mulVec continuous_const).measurable.prodMk measurable_id)
  have hm : Measurable (fun p : BandVector W ℓ × (OffDiagonalEntry W ℓ → ℂ) ↦
      F (splitAssemble p *ᵥ v, splitAssemble p)) :=
    hA.comp (continuous_splitAssemble W ℓ).measurable
  rw [matrixLaw_eq_map_split, lintegral_map hA (continuous_splitAssemble W ℓ).measurable,
    lintegral_prod_symm' _ hm]
  let G (p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ) :=
    J * (diagonalDensity W ℓ (completeDiagonal (O p.1) v p.2) *
      F (p.2, matrixWithAction (O p.1) v p.2))
  have hp : Continuous (fun p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ ↦ (O p.1, p.2)) :=
    ((continuous_assembleOffDiagonal W ℓ).comp continuous_fst).prodMk continuous_snd
  have hd : Measurable (fun p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ ↦
      completeDiagonal (O p.1) v p.2) := ((continuous_completeDiagonal_joint v).comp hp).measurable
  have hM : Measurable (fun p : (OffDiagonalEntry W ℓ → ℂ) × BandVector W ℓ ↦
      matrixWithAction (O p.1) v p.2) := ((continuous_matrixWithAction_joint v).comp hp).measurable
  have hG : Measurable G := measurable_const.mul
    (((measurable_diagonalDensity W ℓ).comp hd).mul (hF.comp (measurable_snd.prodMk hM)))
  calc
    _ = ∫⁻ b, ∫⁻ s, G (b, s) ∂(volume : Measure (BandVector W ℓ)) ∂offDiagonalLaw W ℓ := by
      apply lintegral_congr
      intro b
      exact lintegral_diagonalLaw_action hW (O b) v hv hF
    _ = _ := by
      rw [← lintegral_prod G hG.aemeasurable, lintegral_prod_symm' G hG]

end NHBandPoisson
