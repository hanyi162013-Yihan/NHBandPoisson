module

public import NHBandPoisson.PoissonColumnFixedEndpoint
public import NHBandPoisson.RevisedCoreMeanEvaluation
public import NHBandPoisson.RevisedCoreOpenEvaluation

/-! Section 6.2. Transfer the first moments in (6.8) directly to the
Hilbert–Schmidt estimate (6.7). This uses the endpoint comparison at a
fixed size and does not require a separate tail integration argument. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The endpoint bound transfers at a loss of at most 512, independently
of W, the path length, the window and the shift. -/
theorem poisson_evaluation_of_end_columns (hw : 0 < W) (hn : 2 ≤ n)
    (k : Fin n) (w : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Site W 2,
      let F := fun X ↦ ‖revisedCoreInverseWindow (revisedCoreEnds W hn i) k
        (revisedCoreCompletion w X)‖
      Integrable F (openMatrixLaw W n) ∧ (∫ X, F X ∂openMatrixLaw W n) ≤ B) :
    Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
    (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤ 512*B := by
  have hs : 0 < Real.sqrt (W:ℝ) := by positivity
  let L := (Real.sqrt (W:ℝ))⁻¹
  have hl : 0 < L := inv_pos.mpr hs
  have hend (i : Site W 2) :
      (∫⁻ X, revisedCoreEndNorm hn k w i X ∂openMatrixLaw W n) ≤ ENNReal.ofReal (L*B) := by
    let a := revisedCoreEnds W hn i
    let H := fun X ↦ ‖revisedCoreInverseWindow a k (revisedCoreCompletion w X)‖
    have he (X : BandMatrix W n) : revisedCoreEndNorm hn k w i X =
        ENNReal.ofReal L * ENNReal.ofReal (H X) := by
      rw [← ENNReal.ofReal_mul hl.le,revisedCoreEndNorm,revisedCoreNorm_open_eq]
      simp [L,H,a,div_eq_inv_mul,revisedCoreInverseWindow,revisedCoreOpenWindow,
        revisedCoreColumn,shiftedBandMatrix]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hl.le]
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [← ofReal_integral_eq_lintegral_ofReal (h i).1 (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h i).2
  have he b := revisedCoreEndMap_mean_le hw hn k w b hend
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
      ENNReal.ofReal (512*B) := by
    refine (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (hle X)).trans ?_
    simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add (hpos _ _) (hpos _ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (hg _).ennreal_ofReal]
    refine (mul_le_mul' le_rfl (add_le_add (he 0) (he 1))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    unfold L
    field_simp
    ring
  have hi : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi h0).trans_le hI)⟩


/-- The two rates in the endpoint comparison survive in (6.7).
The first term uses the distance from the outer edge of the window. -/
theorem poisson_equation_6_7_two_terms {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ C > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ hn : 2 ≤ n, ∀ w ∈ bulk δ,
    ∀ k : Fin n, ∀ r : ℕ, 2 ≤ r → r ≤ k.val → k.val+r < n →
    Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
    (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤ C * Real.sqrt W *
      (Real.exp (-(3/32-ε)*(((r-1:ℕ):ℝ)/probeRatioScale W (‖w‖^2))) + Real.exp (-b*W)) := by
  obtain ⟨m,hm,C,hC,b,hb,h⟩ := poisson_equation_6_8_two_terms hδ hδ' hε hε'
  refine ⟨m,hm,512*C,by positivity,b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hL hL' hn w hz k r hr hk hk'
  rw [mul_assoc 512,mul_assoc 512]
  apply poisson_evaluation_of_end_columns hw hn k w (by positivity)
  intro i
  have hx : revisedCoreEnd (revisedCoreEnds W hn i).1 := revisedCoreEndBlock_end hn i.1
  apply hW n hL hL' w hz _ hx k (r-1)
  intro a ha
  have ha' := (Finset.mem_filter.mp ha).2
  unfold OpenAdjacent at ha'
  unfold openBlockDistance
  unfold revisedCoreEnd at hx
  omega

theorem poisson_equation_6_7_fixed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ hn : 2 ≤ n, ∀ w ∈ bulk δ,
    ∀ k : Fin n, ∀ r : ℕ, 2 ≤ r → r ≤ k.val → k.val+r < n →
    Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
    (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
      C * Real.sqrt W * Real.exp (-d*r/W) := by
  obtain ⟨m,hm,C,hC,d,hd,h⟩ := poisson_equation_6_8_fixed hδ hδ'
  refine ⟨m,hm,512*C,by positivity,d/2,half_pos hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hL hL' hn w hz k r hr hk hk'
  rw [mul_assoc 512,mul_assoc 512]
  apply poisson_evaluation_of_end_columns hw hn k w (by positivity)
  intro i
  have hx : revisedCoreEnd (revisedCoreEnds W hn i).1 := revisedCoreEndBlock_end hn i.1
  have hi := hW n hL hL' w hz _ hx k (r-1) (by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    unfold OpenAdjacent at ha'
    unfold openBlockDistance
    unfold revisedCoreEnd at hx
    omega)
  refine ⟨hi.1, hi.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))⟩
  have hrr : (r:ℝ) ≤ 2*((r-1:ℕ):ℝ) := by exact_mod_cast (show r ≤ 2*(r-1) by omega)
  have hw' : 0 < (W:ℝ) := by positivity
  field_simp
  nlinarith

end NHBandPoisson

