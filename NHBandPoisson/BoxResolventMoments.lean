module

public import NHBandPoisson.IndependentRowLaw
public import NHBandPoisson.BoxSpectralMinors

/-! Integrate the conditional row moment under the actual Gaussian box laws. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem continuous_shiftedBandMatrix (z : ℂ) :
    Continuous (fun A : BandMatrix W ℓ ↦ shiftedBandMatrix A z) :=
  continuous_id.sub continuous_const

theorem continuous_adjugate_apply {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    Continuous (fun A : Matrix I I ℂ ↦ A.adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply Continuous.matrix_det
  refine continuous_matrix fun k l ↦ ?_
  by_cases h : k = j
  · subst k
    simpa using (continuous_const (y := ((Pi.single i (1 : ℂ)) : I → ℂ) l))
  · simpa [Matrix.updateRow_apply, h] using
      (continuous_id.matrix_elem k l : Continuous (fun A : Matrix I I ℂ ↦ A k l))

theorem measurable_complexMatrixInverse {I : Type*} [Fintype I] [DecidableEq I] :
    Measurable (fun A : Matrix I I ℂ ↦ A⁻¹) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (continuous_id.matrix_det.measurable.inv).mul (continuous_adjugate_apply i j).measurable

theorem principalMinor_shiftedBandMatrix (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    principalMinor (shiftedBandMatrix A z) i = principalMinor A i - z • 1 := by
  ext j k
  have hjk : j.val = k.val ↔ j = k := Subtype.val_injective.eq_iff
  simp [principalMinor, shiftedBandMatrix, Matrix.one_apply, hjk]

private theorem measurableSet_shiftedPrincipalMinor_det_ne_zero (z : ℂ) (i : Site W ℓ) :
    MeasurableSet {A : BandMatrix W ℓ | (principalMinor (shiftedBandMatrix A z) i).det ≠ 0} := by
  have h : Continuous (fun A : BandMatrix W ℓ ↦ (principalMinor (shiftedBandMatrix A z) i).det) :=
    ((continuous_shiftedBandMatrix z).matrix_submatrix Subtype.val Subtype.val).matrix_det
  exact (measurableSet_singleton (0 : ℂ)).compl.preimage h.measurable

private theorem measurable_resolventColumnMoment (z : ℂ) (i : Site W ℓ) (S : Finset (Site W ℓ)) (q : ℝ) :
    Measurable (fun A : BandMatrix W ℓ ↦
      ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q)) := by
  apply ENNReal.measurable_ofReal.comp
  apply (measurable_realRpow_const q).comp
  unfold restrictedMass
  apply Finset.measurable_fun_sum
  intro j _
  exact (((measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable).eval_matrix
    (i := j) (j := i)).norm.pow_const 2)

/-- Almost every exterior gives an invertible shifted principal minor when
the assembled matrix has this property almost surely. -/
theorem ae_boxRowExterior_minor_ne_zero (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (i : Site W ℓ)
    (h : ∀ᵐ A ∂((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i),
      (principalMinor (shiftedBandMatrix A z) i).det ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det ≠ 0 := by
  have hprod := (ae_map_iff (continuous_assembleSplitBoxRow P i).measurable.aemeasurable
    (measurableSet_shiftedPrincipalMinor_det_ne_zero z i)).mp h
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  have hx' : ∀ᵐ y ∂Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det ≠ 0 := by
    filter_upwards [hx] with y hy
    simpa only [assembleSplitBoxRow, shiftedPrincipalMinor_addGaussianRow] using hy
  obtain ⟨_, hy⟩ := hx'.exists
  exact hy

/-- The full-column bound averaged over the exterior of the chosen row. -/
theorem lintegral_boxResolventColumn_le (P : BoxEntrySupport W ℓ) [DecidablePred P] (hW : 0 < W)
    (z : ℂ) (i : Site W ℓ) (hpi : P (i,i)) (S : Finset (Site W ℓ)) {q : ℝ}
    (hq₀ : 0 < q) (hq : q < 1)
    (h : ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det ≠ 0) :
    (∫⁻ A, ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q)
      ∂((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i)) ≤
      ∫⁻ x, ENNReal.ofReal ((1 + (1 - q)⁻¹) *
          (restrictedMass S (pinnedRowCandidate (assembleBoxRowExterior P i x) z i) /
            (2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
              ∑ j : BoxRowColumns P i, ‖pinnedRowCandidate (assembleBoxRowExterior P i x) z i j.val‖ ^ 2)) ^ q)
        ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W) := by
  let F (A : BandMatrix W ℓ) :=
    ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q)
  have hF : Measurable F := measurable_resolventColumnMoment z i S q
  have hG : Measurable (fun x ↦ F (assembleSplitBoxRow P i x)) :=
    hF.comp (continuous_assembleSplitBoxRow P i).measurable
  change (∫⁻ A, F A ∂_) ≤ _
  rw [lintegral_map hF (continuous_assembleSplitBoxRow P i).measurable, lintegral_prod _ hG.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  let e := Function.Embedding.subtype (fun j ↦ P (i,j))
  have hi : i ∈ Set.range e := ⟨⟨i,hpi⟩,rfl⟩
  simp_rw [entryLaw_eq_circularGaussian]
  exact lintegral_conditional_resolventColumn_le (assembleBoxRowExterior P i x) z i e hi hx S
    (by positivity) hq₀ hq

/-- A column restricted to active sites has a uniform moment bound independent
of the exterior and the chosen spectral parameter. -/
theorem lintegral_boxResolventColumn_active_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0 < W) (z : ℂ) (i : Site W ℓ) (hpi : P (i,i)) (S : Finset (Site W ℓ))
    (hS : ∀ j ∈ S, P (i,j)) {q : ℝ} (hq₀ : 0 < q) (hq : q < 1)
    (h : ∀ᵐ x ∂Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W),
      (principalMinor (shiftedBandMatrix (assembleBoxRowExterior P i x) z) i).det ≠ 0) :
    (∫⁻ A, ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q)
      ∂((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W))).map (assembleSplitBoxRow P i)) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) * (3 * (W : ℝ)) ^ q) := by
  refine (lintegral_boxResolventColumn_le P hW z i hpi S hq₀ hq h).trans ?_
  let μ := Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)
  let s : ℝ := 2 * (((6 * (W : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hInv : s⁻¹ = 3 * (W : ℝ) := by
    unfold s
    push_cast
    have hw : (W : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hR (x : BoxRowExterior P i → ℂ) :
      restrictedMass S (pinnedRowCandidate (assembleBoxRowExterior P i x) z i) /
        (s * ∑ j : BoxRowColumns P i, ‖pinnedRowCandidate (assembleBoxRowExterior P i x) z i j.val‖ ^ 2) ≤
      3 * (W : ℝ) := by
    let v := pinnedRowCandidate (assembleBoxRowExterior P i x) z i
    let U := ∑ j : BoxRowColumns P i, ‖v j.val‖ ^ 2
    let j₀ : BoxRowColumns P i := ⟨i,hpi⟩
    have h₁ : 1 ≤ U := by
      have h := Finset.single_le_sum (f := fun j : BoxRowColumns P i ↦ ‖v j.val‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      simpa only [j₀, v, pinnedRowCandidate_at_pin, norm_one, one_pow] using h
    have hsub : restrictedMass S v ≤ U := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ P (i,j)), ‖v j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS j hj⟩)
            (fun _ _ _ ↦ sq_nonneg _)
        _ = _ := by
          simpa only [Finset.subtype_univ, U] using
            (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j ↦ P (i,j)) (fun j ↦ ‖v j‖ ^ 2)).symm
    rw [← hInv]
    change restrictedMass S v / (s * U) ≤ s⁻¹
    apply (div_le_iff₀ (mul_pos hs (zero_lt_one.trans_le h₁))).mpr
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    exact hsub
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal ((1 + (1 - q)⁻¹) * (3 * (W : ℝ)) ^ q) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow _ (hR x) hq₀.le
      exact div_nonneg (restrictedMass_nonneg _ _)
        (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem ae_ringShiftedPrincipalMinor_ne_zero (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ, (principalMinor (shiftedBandMatrix A z) i).det ≠ 0 := by
  filter_upwards [ae_ring_det_shift_submatrix_ne_zero hW (Function.Embedding.subtype (fun j ↦ j ≠ i)) z] with A h
  rw [principalMinor_shiftedBandMatrix]
  exact h

theorem ae_openShiftedPrincipalMinor_ne_zero (hW : 0 < W) (z : ℂ) (i : Site W ℓ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (principalMinor (shiftedBandMatrix A z) i).det ≠ 0 := by
  filter_upwards [ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.subtype (fun j ↦ j ≠ i)) z] with A h
  rw [principalMinor_shiftedBandMatrix]
  exact h

/-- The fractional-moment bound (3.4) for arbitrary active subsets of a
periodic block-box row. -/
theorem lintegral_ringResolventColumn_active_le (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (S : Finset (Site W ℓ)) (hS : ∀ j ∈ S, Adjacent i.1 j.1) {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ A, ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q) ∂matrixLaw W ℓ) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) * (3 * (W : ℝ)) ^ q) := by
  rw [matrixLaw_eq_map_splitBoxRow W ℓ i]
  apply lintegral_boxResolventColumn_active_le (fun p ↦ Adjacent p.1.1 p.2.1) hW z i
    (Or.inl rfl) S hS hq₀ hq
  apply ae_boxRowExterior_minor_ne_zero
  rw [← matrixLaw_eq_map_splitBoxRow]
  exact ae_ringShiftedPrincipalMinor_ne_zero hW z i

/-- The same fractional-moment bound holds on the ordinary open chain. -/
theorem lintegral_openResolventColumn_active_le (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    (S : Finset (Site W ℓ)) (hS : ∀ j ∈ S, OpenAdjacent i.1 j.1) {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ A, ENNReal.ofReal ((restrictedMass S ((shiftedBandMatrix A z)⁻¹.col i)) ^ q) ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal ((1 + (1 - q)⁻¹) * (3 * (W : ℝ)) ^ q) := by
  rw [openMatrixLaw_eq_map_splitBoxRow W ℓ i]
  apply lintegral_boxResolventColumn_active_le (fun p ↦ OpenAdjacent p.1.1 p.2.1) hW z i
    (Or.inl rfl) S hS hq₀ hq
  apply ae_boxRowExterior_minor_ne_zero
  rw [← openMatrixLaw_eq_map_splitBoxRow]
  exact ae_openShiftedPrincipalMinor_ne_zero hW z i

end NHBandPoisson
