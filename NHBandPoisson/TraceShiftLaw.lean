module

public import NHBandPoisson.DiagonalSplit
public import NHBandPoisson.GaussianInverseMoment
public import NHBandPoisson.OpenBox
public import NHBandPoisson.Intensity

/-! The independent scalar shift that gives the finite-volume mean density. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Reciprocal of the number of sites, used as a common trace coefficient. -/
noncomputable def traceCoefficient (W ℓ : ℕ) : ℂ :=
  (Fintype.card (Site W ℓ) : ℂ)⁻¹

/-- The normalized trace on the independent diagonal entries. -/
noncomputable def meanDiagonal (d : BandVector W ℓ) : ℂ :=
  gaussianRowAction (fun _ ↦ traceCoefficient W ℓ) d

theorem continuous_meanDiagonal (W ℓ : ℕ) : Continuous (meanDiagonal (W := W) (ℓ := ℓ)) :=
  continuous_gaussianRowAction _

/-- The component of the diagonal orthogonal to the constant vector. -/
noncomputable def centeredDiagonal (d : BandVector W ℓ) : BandVector W ℓ :=
  gaussianRowResidual (fun _ : Site W ℓ ↦ 1) d

theorem continuous_centeredDiagonal (W ℓ : ℕ) : Continuous (centeredDiagonal (W := W) (ℓ := ℓ)) :=
  continuous_gaussianRowResidual _

theorem meanDiagonal_eq_scaled_action (d : BandVector W ℓ) :
    meanDiagonal d = traceCoefficient W ℓ * gaussianRowAction (fun _ ↦ 1) d := by
  simp only [meanDiagonal, gaussianRowAction, one_mul, Finset.mul_sum]

theorem centeredDiagonal_add_mean (d : BandVector W ℓ) (i : Site W ℓ) :
    centeredDiagonal d i + meanDiagonal d = d i := by
  rw [meanDiagonal_eq_scaled_action]
  simp only [centeredDiagonal, gaussianRowResidual, gaussianRowLift, Pi.sub_apply,
    norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    map_one, one_div, traceCoefficient, Complex.ofReal_natCast]
  ring

/-- The circular Gaussian variance of the normalized trace. -/
noncomputable def traceShiftVariance (W ℓ : ℕ) : ℝ≥0 :=
  gaussianRowActionVariance ((6 * (W : ℝ≥0))⁻¹) (fun _ : Site W ℓ ↦ traceCoefficient W ℓ)

theorem traceShiftVariance_eq (hW : 0 < W) (hℓ : 0 < ℓ) :
    traceShiftVariance W ℓ = (6 * (W : ℝ≥0))⁻¹ / (W * ℓ : ℕ) := by
  let N := Fintype.card (Site W ℓ)
  have hN : 0 < N := by dsimp [N]; rw [card_site]; exact Nat.mul_pos hW hℓ
  have hc : ‖traceCoefficient W ℓ‖₊ = (N : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    simp [traceCoefficient, N]
  unfold traceShiftVariance gaussianRowActionVariance
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow]
  rw [show (W * ℓ : ℕ) = N from (card_site W ℓ).symm]
  have hN' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  rfl

theorem traceShiftVariance_pos (hW : 0 < W) (hℓ : 0 < ℓ) : 0 < traceShiftVariance W ℓ := by
  rw [traceShiftVariance_eq hW hℓ]
  positivity

noncomputable def centeredDiagonalLaw (W ℓ : ℕ) : Measure (BandVector W ℓ) :=
  (diagonalLaw W ℓ).map centeredDiagonal

instance (W ℓ : ℕ) : IsProbabilityMeasure (centeredDiagonalLaw W ℓ) := by
  unfold centeredDiagonalLaw
  infer_instance

theorem diagonalLaw_map_mean_centered (hW : 0 < W) (hℓ : 0 < ℓ) :
    (diagonalLaw W ℓ).map (fun d ↦ (meanDiagonal d, centeredDiagonal d)) =
      (circularGaussian (traceShiftVariance W ℓ)).prod (centeredDiagonalLaw W ℓ) := by
  have hN : 0 < Fintype.card (Site W ℓ) := by rw [card_site]; exact Nat.mul_pos hW hℓ
  have ho : 0 < ∑ i : Site W ℓ, ‖(1 : ℂ)‖ ^ 2 := by
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast hN
  have hindep : IndepFun (gaussianRowAction (fun _ : Site W ℓ ↦ 1)) centeredDiagonal (diagonalLaw W ℓ) := by
    unfold diagonalLaw
    simp_rw [entryLaw_eq_circularGaussian]
    exact indepFun_gaussianRowAction_residual ((6 * (W : ℝ≥0))⁻¹) (fun _ : Site W ℓ ↦ 1) ho
  have hMean : IndepFun (meanDiagonal (W := W) (ℓ := ℓ)) centeredDiagonal (diagonalLaw W ℓ) := by
    let scale (t : ℂ) := traceCoefficient W ℓ * t
    have hScale : Measurable scale := (continuous_const.mul continuous_id).measurable
    have h := hindep.comp hScale measurable_id
    have he : scale ∘ gaussianRowAction (fun _ : Site W ℓ ↦ 1) = meanDiagonal :=
      funext fun d ↦ (meanDiagonal_eq_scaled_action d).symm
    rw [he, Function.id_comp] at h
    exact h
  have hmap : (diagonalLaw W ℓ).map meanDiagonal = circularGaussian (traceShiftVariance W ℓ) := by
    unfold diagonalLaw
    simp_rw [entryLaw_eq_circularGaussian]
    exact map_gaussianRowAction_circularGaussian ((6 * (W : ℝ≥0))⁻¹) (fun _ : Site W ℓ ↦ traceCoefficient W ℓ)
  rw [hMean.map_prod_eq_prod_map_map (continuous_meanDiagonal W ℓ).measurable.aemeasurable
    (continuous_centeredDiagonal W ℓ).measurable.aemeasurable, hmap, centeredDiagonalLaw]

/-- The periodic ensemble with its diagonal centered before reassembly. -/
noncomputable def centeredRingLaw (W ℓ : ℕ) : Measure (BandMatrix W ℓ) :=
  ((centeredDiagonalLaw W ℓ).prod (offDiagonalLaw W ℓ)).map splitAssemble

instance (W ℓ : ℕ) : IsProbabilityMeasure (centeredRingLaw W ℓ) := by
  unfold centeredRingLaw
  infer_instance

/-- Adding a scalar to the diagonal shifts the whole spectrum. -/
def addScalarMatrix (p : ℂ × BandMatrix W ℓ) : BandMatrix W ℓ := p.2 + p.1 • 1

theorem continuous_addScalarMatrix (W ℓ : ℕ) : Continuous (addScalarMatrix (W := W) (ℓ := ℓ)) :=
  continuous_snd.add (continuous_fst.smul continuous_const)

theorem matrixLaw_eq_map_independentTraceShift (hW : 0 < W) (hℓ : 0 < ℓ) :
    matrixLaw W ℓ =
      ((circularGaussian (traceShiftVariance W ℓ)).prod (centeredRingLaw W ℓ)).map addScalarMatrix := by
  let D := BandVector W ℓ
  let O := OffDiagonalEntry W ℓ → ℂ
  let e (d : D) : ℂ × D := (meanDiagonal d, centeredDiagonal d)
  let E := MeasurableEquiv.prodAssoc (α := ℂ) (β := D) (γ := O)
  let f : ℂ × (D × O) → ℂ × BandMatrix W ℓ := Prod.map id splitAssemble
  have he : Measurable e := (continuous_meanDiagonal W ℓ).measurable.prodMk (continuous_centeredDiagonal W ℓ).measurable
  have hf : Measurable f := measurable_id.prodMap (continuous_splitAssemble W ℓ).measurable
  let μ := (diagonalLaw W ℓ).prod (offDiagonalLaw W ℓ)
  have h₂ : (μ.map (Prod.map e id)).map E =
      (circularGaussian (traceShiftVariance W ℓ)).prod
        ((centeredDiagonalLaw W ℓ).prod (offDiagonalLaw W ℓ)) := by
    rw [← Measure.map_prod_map _ _ he measurable_id, diagonalLaw_map_mean_centered hW hℓ, Measure.map_id]
    exact (measurePreserving_prodAssoc _ _ _).map_eq
  have h₃ : ((μ.map (Prod.map e id)).map E).map f =
      (circularGaussian (traceShiftVariance W ℓ)).prod (centeredRingLaw W ℓ) := by
    rw [h₂, ← Measure.map_prod_map _ _ measurable_id (continuous_splitAssemble W ℓ).measurable,
      Measure.map_id, centeredRingLaw]
  have hA : addScalarMatrix ∘ f ∘ E ∘ Prod.map e id = (splitAssemble (W := W) (ℓ := ℓ)) := by
    funext p i j
    change splitAssemble (centeredDiagonal p.1, p.2) i j +
      (meanDiagonal p.1 • (1 : BandMatrix W ℓ)) i j = splitAssemble p i j
    by_cases h : i = j
    · subst j
      simp only [splitAssemble, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [add_assoc, centeredDiagonal_add_mean]
    · simp [splitAssemble, h]
  rw [matrixLaw_eq_map_split, ← h₃,
    Measure.map_map (continuous_addScalarMatrix W ℓ).measurable hf,
    Measure.map_map ((continuous_addScalarMatrix W ℓ).measurable.comp hf) E.measurable,
    Measure.map_map (((continuous_addScalarMatrix W ℓ).measurable.comp hf).comp E.measurable)
      (he.prodMap measurable_id)]
  change μ.map splitAssemble = μ.map (addScalarMatrix ∘ f ∘ E ∘ Prod.map e id)
  rw [hA]

/-- The centered ordinary path is obtained by deleting the wraparound bonds. -/
noncomputable def centeredOpenLaw (W ℓ : ℕ) : Measure (BandMatrix W ℓ) :=
  (centeredRingLaw W ℓ).map cutPeriodicWrap

instance (W ℓ : ℕ) : IsProbabilityMeasure (centeredOpenLaw W ℓ) := by
  unfold centeredOpenLaw
  infer_instance

theorem openMatrixLaw_eq_map_independentTraceShift (hW : 0 < W) (hℓ : 0 < ℓ) :
    openMatrixLaw W ℓ =
      ((circularGaussian (traceShiftVariance W ℓ)).prod (centeredOpenLaw W ℓ)).map addScalarMatrix := by
  have hE : cutPeriodicWrap ∘ addScalarMatrix =
      (addScalarMatrix (W := W) (ℓ := ℓ)) ∘ Prod.map id cutPeriodicWrap := by
    funext p i j
    change cutPeriodicWrap (p.2 + p.1 • 1) i j =
      cutPeriodicWrap p.2 i j + (p.1 • (1 : BandMatrix W ℓ)) i j
    by_cases h : OpenAdjacent i.1 j.1
    · simp [cutPeriodicWrap, h]
    · have hij : i ≠ j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
      simp [cutPeriodicWrap, h, hij]
  rw [← matrixLaw_map_cutPeriodicWrap, matrixLaw_eq_map_independentTraceShift hW hℓ,
    Measure.map_map (continuous_cutPeriodicWrap W ℓ).measurable (continuous_addScalarMatrix W ℓ).measurable,
    hE, ← Measure.map_map (continuous_addScalarMatrix W ℓ).measurable
      (measurable_id.prodMap (continuous_cutPeriodicWrap W ℓ).measurable),
    ← Measure.map_prod_map _ _ measurable_id (continuous_cutPeriodicWrap W ℓ).measurable,
    Measure.map_id, centeredOpenLaw]

end NHBandPoisson
