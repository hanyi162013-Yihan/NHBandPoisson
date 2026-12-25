module

public import NHBandPoisson.ConstraintDensity
public import NHBandPoisson.GaussianRegression
public import NHBandPoisson.FiniteMeasurePiProduct

/-! The conditional Gaussian matrix law at a prescribed row action. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev BandRows (W ℓ : ℕ) := (i : Site W ℓ) → RowSupport i → ℂ

noncomputable def rowsLaw (W ℓ : ℕ) : Measure (BandRows W ℓ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ entryLaw W

instance (W ℓ : ℕ) : IsProbabilityMeasure (rowsLaw W ℓ) := by
  unfold rowsLaw
  infer_instance

noncomputable def matrixFromRows (x : BandRows W ℓ) : BandMatrix W ℓ :=
  assemble ((entriesAsRows W ℓ).symm x)

theorem continuous_matrixFromRows (W ℓ : ℕ) :
    Continuous (matrixFromRows (W := W) (ℓ := ℓ)) := by
  apply (continuous_assemble W ℓ).comp
  refine continuous_pi fun p ↦ ?_
  simp only [entriesAsRows_symm_apply]
  exact (continuous_apply (⟨p.val.2, p.property⟩ : RowSupport p.val.1)).comp (continuous_apply p.val.1)

theorem measurable_matrixFromRows (W ℓ : ℕ) :
    Measurable (matrixFromRows (W := W) (ℓ := ℓ)) := (continuous_matrixFromRows W ℓ).measurable

theorem matrixFromRows_apply (x : BandRows W ℓ) (i j : Site W ℓ) :
    matrixFromRows x i j = if h : Adjacent i.1 j.1 then x i ⟨j, h⟩ else 0 := by
  unfold matrixFromRows assemble
  simp only [entriesAsRows_symm_apply]

theorem rowsLaw_map_matrixFromRows (W ℓ : ℕ) :
    (rowsLaw W ℓ).map matrixFromRows = matrixLaw W ℓ := by
  have he : (sampleLaw W ℓ).map (entriesAsRows W ℓ) = rowsLaw W ℓ :=
    sampleLaw_map_entriesAsRows W ℓ
  rw [← he, Measure.map_map (measurable_matrixFromRows W ℓ) (entriesAsRows W ℓ).measurable]
  have h : matrixFromRows ∘ entriesAsRows W ℓ = assemble := by
    funext x
    unfold matrixFromRows
    rw [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [h, matrixLaw]

def rowCoefficients (v : BandVector W ℓ) (i : Site W ℓ) : RowSupport i → ℂ :=
  fun j ↦ v j.val

/-- The row actions of the matrix represented by its supported entries. -/
theorem matrixFromRows_mulVec (x : BandRows W ℓ) (v : BandVector W ℓ) (i : Site W ℓ) :
    (matrixFromRows x *ᵥ v) i = gaussianRowAction (rowCoefficients v i) (x i) := by
  rw [matrixFromRows, assemble_mulVec_row_eq_sum]
  simp only [gaussianRowAction, entriesAsRows_symm_apply, rowCoefficients, toDirectedEntry]

/-- Residual rows after removing their regression on the eigenpair constraint. -/
noncomputable def residualRows (v : BandVector W ℓ) (x : BandRows W ℓ) : BandRows W ℓ :=
  fun i ↦ gaussianRowResidual (rowCoefficients v i) (x i)

theorem continuous_residualRows (v : BandVector W ℓ) : Continuous (residualRows v) :=
  continuous_pi fun i ↦
    (continuous_gaussianRowResidual (rowCoefficients v i)).comp (continuous_apply i)

theorem measurable_residualRows (v : BandVector W ℓ) : Measurable (residualRows v) :=
  (continuous_residualRows v).measurable

/-- Restore the component along the constraint direction using a prescribed action s. -/
noncomputable def restoreRows (v s : BandVector W ℓ) (r : BandRows W ℓ) : BandRows W ℓ :=
  fun i ↦ r i + gaussianRowLift (rowCoefficients v i) (s i)

/-- An explicit version of the Gaussian matrix with action s on v, using x as an
unconditioned sample in row coordinates. -/
noncomputable def conditionedMatrix (v s : BandVector W ℓ) (x : BandRows W ℓ) :
    BandMatrix W ℓ :=
  matrixFromRows (restoreRows v s (residualRows v x))

theorem continuous_conditionedMatrix (v : BandVector W ℓ) :
    Continuous (fun p : BandVector W ℓ × BandRows W ℓ ↦ conditionedMatrix v p.1 p.2) := by
  apply (continuous_matrixFromRows W ℓ).comp
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : BandVector W ℓ × BandRows W ℓ ↦
    residualRows v p.2 i + gaussianRowLift (rowCoefficients v i) (p.1 i))
  exact ((continuous_apply i).comp ((continuous_residualRows v).comp continuous_snd)).add
    ((continuous_gaussianRowLift (rowCoefficients v i)).comp
      ((continuous_apply i).comp continuous_fst))

theorem measurable_conditionedMatrix (v : BandVector W ℓ) :
    Measurable (fun p : BandVector W ℓ × BandRows W ℓ ↦ conditionedMatrix v p.1 p.2) :=
  (continuous_conditionedMatrix v).measurable

theorem rowCoefficients_norm_sq_pos (v : BandVector W ℓ)
    (hv : ∀ i, v i ≠ 0) (i : Site W ℓ) :
    0 < ∑ j, ‖rowCoefficients v i j‖ ^ 2 := by
  let j : RowSupport i := ⟨i, Or.inl rfl⟩
  have hj : 0 < ‖rowCoefficients v i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hv i))
  exact hj.trans_le (Finset.single_le_sum (f := fun j ↦ ‖rowCoefficients v i j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

/-- Each prescribed action is satisfied if every row's constraint has positive variance. -/
theorem conditionedMatrix_mulVec_of_row_norm_pos (v s : BandVector W ℓ)
    (hv : ∀ i, 0 < ∑ j, ‖rowCoefficients v i j‖ ^ 2) (x : BandRows W ℓ) :
    conditionedMatrix v s x *ᵥ v = s := by
  funext i
  rw [conditionedMatrix, matrixFromRows_mulVec, restoreRows, gaussianRowAction_add,
    residualRows, gaussianRowAction_residual _ _ (hv i), gaussianRowAction_lift _ _ (hv i), zero_add]

/-- This version satisfies every prescribed constraint, for every realization of x. -/
theorem conditionedMatrix_mulVec (v s : BandVector W ℓ) (hv : ∀ i, v i ≠ 0) (x : BandRows W ℓ) :
    conditionedMatrix v s x *ᵥ v = s :=
  conditionedMatrix_mulVec_of_row_norm_pos v s (rowCoefficients_norm_sq_pos v hv) x

/-- Under the Gaussian law, the full vector of row actions is independent of the
array of all residual entries. -/
theorem rowsLaw_map_action_residual (v : BandVector W ℓ) (hv : ∀ i, v i ≠ 0) :
    (rowsLaw W ℓ).map (fun x ↦ (matrixFromRows x *ᵥ v, residualRows v x)) =
      ((matrixLaw W ℓ).map (fun A ↦ A *ᵥ v)).prod ((rowsLaw W ℓ).map (residualRows v)) := by
  let μ (i : Site W ℓ) : Measure (RowSupport i → ℂ) := Measure.pi fun _ ↦ entryLaw W
  let S (i : Site W ℓ) := gaussianRowAction (rowCoefficients v i)
  let R (i : Site W ℓ) := gaussianRowResidual (rowCoefficients v i)
  have hS (i : Site W ℓ) : Measurable (S i) := (continuous_gaussianRowAction _).measurable
  have hR (i : Site W ℓ) : Measurable (R i) := (continuous_gaussianRowResidual _).measurable
  have hpair (i : Site W ℓ) : (μ i).map (fun x ↦ (S i x, R i x)) =
      ((μ i).map (S i)).prod ((μ i).map (R i)) := by
    have h := indepFun_gaussianRowAction_residual ((6 * (W : ℝ≥0))⁻¹) (rowCoefficients v i)
      (rowCoefficients_norm_sq_pos v hv i)
    exact h.map_prod_eq_prod_map_map (hS i).aemeasurable (hR i).aemeasurable
  have hcombine : Measurable (fun (x : BandRows W ℓ) i ↦ (S i (x i), R i (x i))) :=
    Measurable.of_eval fun i ↦ ((hS i).prodMk (hR i)).comp (measurable_pi_apply i)
  have hsplit : Measurable
      (fun y : (i : Site W ℓ) → ℂ × (RowSupport i → ℂ) ↦ (fun i ↦ (y i).1, fun i ↦ (y i).2)) := by
    fun_prop
  have hAv : Measurable (fun A : BandMatrix W ℓ ↦ A *ᵥ v) :=
    (continuous_id.matrix_mulVec continuous_const).measurable
  have hsm : (rowsLaw W ℓ).map (fun x ↦ matrixFromRows x *ᵥ v) =
      (matrixLaw W ℓ).map (fun A ↦ A *ᵥ v) := by
    rw [← rowsLaw_map_matrixFromRows, Measure.map_map hAv (measurable_matrixFromRows W ℓ)]
    rfl
  have hfunctions : (fun x : BandRows W ℓ ↦ (matrixFromRows x *ᵥ v, residualRows v x)) =
      (fun y : (i : Site W ℓ) → ℂ × (RowSupport i → ℂ) ↦ (fun i ↦ (y i).1, fun i ↦ (y i).2)) ∘
        (fun x i ↦ (S i (x i), R i (x i))) := by
    funext x
    congr 1
    funext i
    exact matrixFromRows_mulVec x v i
  let _ (i : Site W ℓ) : IsProbabilityMeasure (μ i) := by dsimp only [μ]; infer_instance
  have haction : (fun x : BandRows W ℓ ↦ matrixFromRows x *ᵥ v) =
      (fun x i ↦ S i (x i)) := funext fun x ↦ funext (matrixFromRows_mulVec x v)
  rw [hfunctions, ← Measure.map_map hsplit hcombine, ← hsm, haction]
  change ((Measure.pi μ).map (fun x i ↦ (S i (x i), R i (x i)))).map _ =
    ((Measure.pi μ).map (fun x i ↦ S i (x i))).prod
      ((Measure.pi μ).map (fun x i ↦ R i (x i)))
  rw [Measure.pi_map_pi (fun i ↦ ((hS i).prodMk (hR i)).aemeasurable),
    Measure.pi_map_pi (fun i ↦ (hS i).aemeasurable),
    Measure.pi_map_pi (fun i ↦ (hR i).aemeasurable)]
  simp_rw [hpair]
  exact map_pi_prod_split _ _

/-- Gaussian regression disintegrates the actual matrix law. The inner integral
samples the explicit row-regression formula at the prescribed action. -/
theorem lintegral_matrixLaw_regression (v : BandVector W ℓ) (hv : ∀ i, v i ≠ 0)
    {F : BandVector W ℓ × BandMatrix W ℓ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, F (A *ᵥ v, A) ∂matrixLaw W ℓ) =
      ∫⁻ s, ∫⁻ x, F (s, conditionedMatrix v s x) ∂rowsLaw W ℓ
        ∂((matrixLaw W ℓ).map (fun A ↦ A *ᵥ v)) := by
  let ρ := (matrixLaw W ℓ).map (fun A ↦ A *ᵥ v)
  let μ := rowsLaw W ℓ
  let J (x : BandRows W ℓ) := (matrixFromRows x *ᵥ v, residualRows v x)
  let H (p : BandVector W ℓ × BandRows W ℓ) := F (p.1, matrixFromRows (restoreRows v p.1 p.2))
  have hA : Measurable (fun A : BandMatrix W ℓ ↦ A *ᵥ v) :=
    (continuous_id.matrix_mulVec continuous_const).measurable
  have hM := measurable_matrixFromRows W ℓ
  have hR := measurable_residualRows v
  have hJ : Measurable J := (hA.comp hM).prodMk hR
  have hrestore : Measurable (fun p : BandVector W ℓ × BandRows W ℓ ↦ restoreRows v p.1 p.2) := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable (fun p : BandVector W ℓ × BandRows W ℓ ↦
      p.2 i + gaussianRowLift (rowCoefficients v i) (p.1 i))
    exact ((measurable_pi_apply i).comp measurable_snd).add
      ((continuous_gaussianRowLift (rowCoefficients v i)).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
  have hH : Measurable H := hF.comp (measurable_fst.prodMk (hM.comp hrestore))
  have hF' : Measurable (fun A : BandMatrix W ℓ ↦ F (A *ᵥ v, A)) :=
    hF.comp (hA.prodMk measurable_id)
  have hrestored (x : BandRows W ℓ) :
      restoreRows v (matrixFromRows x *ᵥ v) (residualRows v x) = x := by
    funext i
    rw [restoreRows, residualRows, matrixFromRows_mulVec, gaussianRowResidual_add_lift]
  calc
    _ = ∫⁻ x, F (matrixFromRows x *ᵥ v, matrixFromRows x) ∂μ := by
      rw [← rowsLaw_map_matrixFromRows, lintegral_map hF' hM]
    _ = ∫⁻ p, H p ∂(μ.map J) := by
      rw [lintegral_map hH hJ]
      apply lintegral_congr
      intro x
      change F (matrixFromRows x *ᵥ v, matrixFromRows x) =
        F (matrixFromRows x *ᵥ v, matrixFromRows (restoreRows v (matrixFromRows x *ᵥ v) (residualRows v x)))
      rw [hrestored]
    _ = ∫⁻ s, ∫⁻ r, H (s, r) ∂(μ.map (residualRows v)) ∂ρ := by
      change (∫⁻ p, H p ∂((rowsLaw W ℓ).map _)) = _
      rw [rowsLaw_map_action_residual v hv, lintegral_prod _ hH.aemeasurable]
    _ = _ := by
      apply lintegral_congr
      intro s
      have hs : Measurable (fun r : BandRows W ℓ ↦ H (s, r)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_map hs hR]
      rfl

end NHBandPoisson
