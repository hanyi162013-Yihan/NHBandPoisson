module

public import NHBandPoisson.BoxResolventMoments
public import NHBandPoisson.GaussianSpectralRatio

/-! The conditional scalar resolvent response and its exterior average. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Scalar response whose sum is the spectral ratio. -/
noncomputable def resolventRowResponse (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) : ℂ :=
  1 + z * (shiftedBandMatrix A z)⁻¹ i i

/-- The scalar response after taking the expectation over the Gaussian row. -/
theorem integral_resolventRowResponse_addGaussianRow {J : Type*} [Fintype J]
    (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (he : i ∈ Set.range e)
    (hA : ∀ j, A i j = 0) (hB : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < σ) :
    (∫ x, resolventRowResponse (addGaussianRow A i e x) z i
      ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) =
      (Real.exp (-‖z‖ ^ 2 /
        (2 * (gaussianRowActionVariance σ (fun j ↦ pinnedRowCandidate A z i (e j)) : ℝ))) : ℂ) := by
  let a (j : J) := pinnedRowCandidate A z i (e j)
  let F (w : ℂ) := w / (w - z)
  have hF : Measurable F := measurable_id.div (measurable_id.sub_const _)
  have ha : ∃ j, a j ≠ 0 := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j, by simp [a,hj]⟩
  have hR₀ : pinnedRowResidual A z i = -z := by
    rw [pinnedRowResidual_eq_action_sub]
    simp [Matrix.mulVec, dotProduct, hA]
  have hEq : ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
      resolventRowResponse (addGaussianRow A i e x) z i = F (gaussianRowAction a x) := by
    filter_upwards [ae_pinnedRowResidual_addGaussianRow_ne_zero A z i e he hσ] with x hx
    let B := addGaussianRow A i e x
    have hB' : (principalMinor (shiftedBandMatrix B z) i).det ≠ 0 := by
      rw [show principalMinor (shiftedBandMatrix B z) i = _ from shiftedPrincipalMinor_addGaussianRow A z i e x]
      exact hB
    have hBfull := shiftedBandMatrix_det_ne_zero_of_pinnedResidual B z i hB' hx
    have hR : pinnedRowResidual B z i = gaussianRowAction a x - z := by
      simp only [B, pinnedRowResidual_addGaussianRow, a, hR₀, sub_eq_add_neg]
    have hne : gaussianRowAction a x - z ≠ 0 := by rwa [← hR]
    change resolventRowResponse B z i = _
    rw [resolventRowResponse, resolventDiag_eq_inv_residual B z i hB' hBfull, hR]
    unfold F
    field_simp [hne]
    ring
  rw [integral_congr_ae hEq, ← integral_map (continuous_gaussianRowAction a).measurable.aemeasurable
      hF.aestronglyMeasurable, map_gaussianRowAction_circularGaussian]
  exact integral_circularGaussian_ratio (gaussianRowActionVariance_pos hσ ha) z

private theorem measurable_resolventDiag {W ℓ : ℕ} (z : ℂ) (i : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ (shiftedBandMatrix A z)⁻¹ i i) :=
  (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable).eval_matrix

theorem measurable_resolventRowResponse (z : ℂ) (i : Site W ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ resolventRowResponse A z i) :=
  measurable_const.add (measurable_const.mul (measurable_resolventDiag z i))

theorem integrable_resolventRowResponse_of_column_bound {μ : Measure (BandMatrix W ℓ)} [IsFiniteMeasure μ]
    (z : ℂ) (i : Site W ℓ)
    (h : (∫⁻ A, ENNReal.ofReal ((restrictedMass {i} ((shiftedBandMatrix A z)⁻¹.col i)) ^ (1 / 2 : ℝ)) ∂μ) < ∞) :
    Integrable (fun A ↦ resolventRowResponse A z i) μ := by
  have hDiag : Integrable (fun A : BandMatrix W ℓ ↦ (shiftedBandMatrix A z)⁻¹ i i) μ := by
    refine ⟨(measurable_resolventDiag z i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hPow (t : ℝ) (ht : 0 ≤ t) : (t ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = t := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
      norm_num
    simpa only [restrictedMass, Finset.sum_singleton, Matrix.col_apply, hPow _ (norm_nonneg _)] using h
  exact (integrable_const _).add (hDiag.const_mul z)

theorem integrable_ringResolventRowResponse (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    Integrable (fun A : BandMatrix W ℓ ↦ resolventRowResponse A z i) (matrixLaw W ℓ) := by
  apply integrable_resolventRowResponse_of_column_bound
  refine (lintegral_ringResolventColumn_active_le hW z i {i} ?_ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).trans_lt ENNReal.ofReal_lt_top
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  exact Or.inl rfl

theorem integrable_openResolventRowResponse (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    Integrable (fun A : BandMatrix W ℓ ↦ resolventRowResponse A z i) (openMatrixLaw W ℓ) := by
  apply integrable_resolventRowResponse_of_column_bound
  refine (lintegral_openResolventColumn_active_le hW z i {i} ?_ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).trans_lt ENNReal.ofReal_lt_top
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  exact Or.inl rfl

/-- The exterior row variance, expressed as the Gaussian component variance. -/
noncomputable def exteriorRowComponentVariance (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (i : Site W ℓ) (x : BoxRowExterior P i → ℂ) : ℝ≥0 :=
  gaussianRowActionVariance ((6 * (W : ℝ≥0))⁻¹) (fun j : BoxRowColumns P i ↦
    pinnedRowCandidate (assembleBoxRowExterior P i x) z i j.val)

/-- The exterior average of the scalar Gaussian factor in (3.1). -/
noncomputable def exteriorGaussianRowAverage (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (i : Site W ℓ) : ℂ :=
  ∫ x, (Real.exp (-‖z‖ ^ 2 / (2 * (exteriorRowComponentVariance P z i x : ℝ))) : ℂ)
    ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)

theorem integral_resolventRowResponse_eq_exterior (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0 < W) (z : ℂ) (i : Site W ℓ) (hi : P (i,i))
    (μ : Measure (BandMatrix W ℓ))
    (hμ : μ = ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
      (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i))
    (hB : ∀ᵐ A ∂μ, (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hI : Integrable (fun A ↦ resolventRowResponse A z i) μ) :
    (∫ A, resolventRowResponse A z i ∂μ) = exteriorGaussianRowAverage P z i := by
  let G (p : (BoxRowExterior P i → ℂ) × (BoxRowColumns P i → ℂ)) :=
    resolventRowResponse (assembleSplitBoxRow P i p) z i
  let η := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let η' := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  have hM := (continuous_assembleSplitBoxRow P i).measurable
  have hF := measurable_resolventRowResponse z i
  have hG : Integrable G (η.prod η') :=
    (integrable_map_measure hF.aestronglyMeasurable hM.aemeasurable).mp (hμ ▸ hI)
  have hExt := ae_boxRowExterior_minor_ne_zero P z i (hμ ▸ hB)
  rw [hμ, integral_map hM.aemeasurable hF.aestronglyMeasurable]
  change (∫ p, G p ∂η.prod η') = _
  rw [integral_prod G hG]
  unfold exteriorGaussianRowAverage
  apply integral_congr_ae
  filter_upwards [hExt] with x hx
  let A := assembleBoxRowExterior P i x
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  have he : i ∈ Set.range e := ⟨⟨i,hi⟩,rfl⟩
  have hA (j : Site W ℓ) : A i j = 0 := by by_cases h : P (i,j) <;> simp [A, assembleBoxRowExterior, h]
  change (∫ y, resolventRowResponse (addGaussianRow A i e y) z i ∂η') = _
  unfold η'
  simp_rw [entryLaw_eq_circularGaussian]
  exact integral_resolventRowResponse_addGaussianRow A z i e he hA hx (by positivity)

theorem integral_ringResolventRowResponse_eq_exterior (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    (∫ A, resolventRowResponse A z i ∂matrixLaw W ℓ) =
      exteriorGaussianRowAverage (fun p ↦ Adjacent p.1.1 p.2.1) z i :=
  integral_resolventRowResponse_eq_exterior _ hW z i (Or.inl rfl) (matrixLaw W ℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ i) (ae_ringShiftedPrincipalMinor_ne_zero hW z i)
    (integrable_ringResolventRowResponse hW z i)

theorem integral_openResolventRowResponse_eq_exterior (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    (∫ A, resolventRowResponse A z i ∂openMatrixLaw W ℓ) =
      exteriorGaussianRowAverage (fun p ↦ OpenAdjacent p.1.1 p.2.1) z i :=
  integral_resolventRowResponse_eq_exterior _ hW z i (Or.inl rfl) (openMatrixLaw W ℓ)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ i) (ae_openShiftedPrincipalMinor_ne_zero hW z i)
    (integrable_openResolventRowResponse hW z i)

end NHBandPoisson
