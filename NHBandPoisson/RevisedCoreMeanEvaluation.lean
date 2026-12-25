module

public import NHBandPoisson.RevisedCoreMeanEnd

/-! Equation (6.7). Evaluate in coordinates orthonormal for the sum
of the two boundary trace norms. The result is independent of the
normalization matrix and has an ordinary, finite first moment. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- Hilbert–Schmidt norm of the evaluation, using the least-squares
extension from boundary traces. This definition is measurable without
choosing a measurable family of orthonormal bases. -/
def revisedCoreEvaluationNorm (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (X : BandMatrix W n) :=
  Real.sqrt (matrixSquareMass (revisedCoreEndMap hn k w 0 X) +
    matrixSquareMass (revisedCoreEndMap hn k w 1 X))

theorem measurable_revisedCoreEvaluationNorm (hn : 2 ≤ n) (k : Fin n) (w : ℂ) :
    Measurable (revisedCoreEvaluationNorm (W:=W) hn k w) :=
  ((measurable_matrixSquareMass.comp (measurable_revisedCoreEndMap W hn k w 0)).add
    (measurable_matrixSquareMass.comp (measurable_revisedCoreEndMap W hn k w 1))).sqrt

theorem revisedCoreEvaluationNorm_eq (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (X : BandMatrix W n)
    (T : BandMatrix W 2)
    (hT : revisedCoreGram (fun b ↦ revisedCoreTraces hn w X b * T) = 1)
    (hT' : T * Tᴴ = (revisedCoreGram (revisedCoreTraces hn w X))⁻¹) :
    revisedCoreEvaluationNorm hn k w X = Real.sqrt (matrixSquareMass (revisedCoreTarget hn k w X*T)) := by
  let A := revisedCoreTarget hn k w X*T
  let D (b : Fin 2) := revisedCoreTraces hn w X b*T
  have he (b : Fin 2) : revisedCoreEndMap hn k w b X = A * (D b)ᴴ := by
    simp only [revisedCoreEndMap,revisedCoreEvaluator,← hT',A,D,conjTranspose_mul,Matrix.mul_assoc]
  have hh (b : Fin 2) : A*(D b)ᴴ*(A*(D b)ᴴ)ᴴ = A*((D b)ᴴ*D b)*Aᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  unfold revisedCoreEvaluationNorm
  rw [he,he,← revisedCore_trace_mass,← revisedCore_trace_mass,← revisedCore_trace_mass,
    ← Complex.add_re,← Matrix.trace_add,hh,hh,← Matrix.add_mul,← Matrix.mul_add]
  change Real.sqrt (A * revisedCoreGram (fun b ↦ revisedCoreTraces hn w X b * T) * Aᴴ).trace.re = _
  rw [hT,Matrix.mul_one]

theorem ae_revisedCoreEvaluationNorm (hW : 0 < W) (hn : 2 ≤ n) (k : Fin n) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, ∃ T : BandMatrix W 2,
      revisedCoreGram (fun b ↦ revisedCoreTraces hn w X b * T) = 1 ∧
      revisedCoreEvaluationNorm hn k w X = Real.sqrt (matrixSquareMass (revisedCoreTarget hn k w X*T)) := by
  have hD := ae_revisedCoreDirichlet_det (n:=n) hW w
  rw [openMatrixLaw,(measurableEmbedding_assembleOpen W n).ae_map_iff] at hD ⊢
  filter_upwards [hD,ae_revisedCoreRefill_det hW hn w] with x hx hZ
  obtain ⟨Z,hY⟩ := hZ.exists
  have hu := revisedCoreRefill_right_inverse hn w x hx Z hY
  have hV := revisedCoreGram_unit _ Z (Matrix.isUnit_det_of_right_inverse hu).ne_zero
  obtain ⟨T,hT,hT',_⟩ := revisedCoreGram_diagonalize _ hV
  exact ⟨T,hT,revisedCoreEvaluationNorm_eq hn k w _ T hT hT'⟩

/-- The full expectation has exponential decay, with no additive
exceptional probability term. -/
theorem revisedCore_equation_6_7 {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W≤n → n≤W^2 → ∀ hn : 2 ≤ n,
      ∀ w ∈ bulk δ, ∀ k : Fin n, ∀ r : ℕ, 2 ≤ r → r ≤ k.val → k.val+r<n →
      Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
      (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
        C*Real.sqrt W*Real.exp (-d*r/W) := by
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_end_map_mean hδ hδ'
  refine ⟨d,hd,2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw n hL hL' hn w hz k r hr hk hk'
  let μ := openMatrixLaw W n
  let F := revisedCoreEvaluationNorm (W:=W) hn k w
  let g (b : Fin 2) (X : BandMatrix W n) := revisedCoreHS W (revisedCoreEndMap hn k w b X)
  have hwp : 0 < (W:ℝ) := by positivity
  have hF : Measurable F := measurable_revisedCoreEvaluationNorm hn k w
  have h0 : 0 ≤ᵐ[μ] F := .of_forall fun _ ↦ Real.sqrt_nonneg _
  have hg (b) : Measurable (g b) :=
    (measurable_matrixSquareMass.comp (measurable_revisedCoreEndMap W hn k w b)).sqrt.div_const _
  have hpos (b X) : 0 ≤ g b X := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle (X) : F X ≤ Real.sqrt W * (g 0 X + g 1 X) := by
    unfold g revisedCoreHS
    rw [← add_div,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hwp).ne']
    unfold F revisedCoreEvaluationNorm
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (matrixSquareMass_nonneg _),Real.sq_sqrt (matrixSquareMass_nonneg _)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  have hI : (∫⁻ X, ENNReal.ofReal (F X) ∂μ) ≤
      ENNReal.ofReal (2*C*Real.sqrt W*Real.exp (-d*r/W)) := by
    refine (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (hle X)).trans ?_
    simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add (hpos _ _) (hpos _ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hg _).ennreal_ofReal]
    have he := hW n hL hL' hn w hz k r hr hk hk'
    refine (mul_le_mul' le_rfl (add_le_add (he 0) (he 1))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  have hi : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi h0).trans_le hI)⟩


end NHBandPoisson

