module

public import NHBandPoisson.SchurFlagSupportedGaussianGraph
public import NHBandPoisson.DependentDensityProduct

/-! Integrating the free entries in the global affine chart produces the
Gaussian density and regression law of its row constraints. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix BigOperators NNReal ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
variable (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
variable (q : SchurFlagSupportedPivots (k := k) S)

abbrev SchurFlagSplitRows (q : SchurFlagSupportedPivots (k := k) S) :=
  ∀ r : R, Fin k ⊕ SchurFlagFreeLabel S q r → ℂ

def schurFlagRowRegression {σ : ℝ≥0} (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : Measure (SchurFlagSplitRows S q) :=
  let P (r : R) := schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) V r
  let B (r : R) := (P r)⁻¹ * schurFlagFreeRowAction S q V r
  let C (r : R) := constraintPivotMatrix (P r) (P r * B r)
  let K (r : R) := kernelCoordinateProjection (constraintKernelGraph (B r))
  let u (r : R) := gaussianConstraintLift (C r) ((V*A) r)
  (Measure.pi (fun r : R ↦ Measure.pi (fun _ : Fin k ⊕ SchurFlagFreeLabel S q r ↦ circularGaussian σ))).map
    (fun (x : SchurFlagSplitRows S q) r ↦ K r *ᵥ x r + u r)

def schurFlagRowConstraintDensity (σ : ℝ≥0) (V : Matrix R (Fin k) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) : ℝ≥0∞ :=
  ∏ r : R, gaussianConstraintRowDensity σ
    (constraintPivotMatrix (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) V r)
      (schurFlagFreeRowAction S q V r)) ((V*A) r)

set_option maxHeartbeats 2400000 in
/-- The product density on the Gaussian Schur fibre integrates to the
density of the constrained values times their joint regression expectation. -/
theorem lintegral_schurFlagGaussianFibre {W : ℕ} (hW : 0 < W)
    (V : Matrix R (Fin k) ℂ) (A : Matrix (Fin k) (Fin k) ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q) V r).det ≠ 0)
    {F : SchurFlagSplitRows S q → ℝ≥0∞} (hF : Measurable F) :
    let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
    let a := schurFlagSupportedPivotEmbedding S q
    let B := schurFlagFreeMatrix S q
    let d := ∏ r : R, ‖(schurFlagRowPivotBlock a V r).det‖ ^ 2
    (∫⁻ b : SchurFlagFreeRows S q,
      (ENNReal.ofReal d)⁻¹ *
        schurFlagSplitDensity S q W (schurFlagPivotCoordinates k m (schurFlagSolvePivots a V A (B b)),b) *
        F (schurFlagGaussianGraphRows S q V A b)) =
      schurFlagRowConstraintDensity S q σ V A *
        ∫⁻ x, F x ∂schurFlagRowRegression S q (σ := σ) V A := by
  intro σ a U d
  have hσ : 0 < σ := by positivity
  let P (r : R) := schurFlagRowPivotBlock a V r
  let B (r : R) := (P r)⁻¹ * schurFlagFreeRowAction S q V r
  let q₀ (r : R) := (V*A) r
  let G (r : R) (y : SchurFlagFreeLabel S q r → ℂ) :=
    constraintKernelGraph (B r) *ᵥ y + gaussianConstraintPivotShift (P r) (q₀ r)
  let D (r : R) := ‖(P r).det‖ ^ 2
  let c := (2 * Real.pi * (σ : ℝ))⁻¹
  let e (r : R) (y : SchurFlagFreeLabel S q r → ℂ) :=
    ENNReal.ofReal (Real.exp (-directionLengthSq (G r y) / (2 * (σ : ℝ))))
  let f (r : R) (y : SchurFlagFreeLabel S q r → ℂ) :=
    ENNReal.ofReal (c ^ Fintype.card (Fin k ⊕ SchurFlagFreeLabel S q r) / D r) * e r y
  let g (b : SchurFlagFreeRows S q) (r : R) := G r (b r)
  have hG (r : R) : Measurable (G r) :=
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const).measurable
  have hg : Measurable g := Measurable.of_eval (fun r ↦ (hG r).comp (measurable_pi_apply r))
  have he (r : R) : Measurable (e r) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (((continuous_directionLengthSq.measurable.comp (hG r)).neg).div_const _))
  have hf (r : R) : Measurable (f r) := (he r).const_mul _
  have hDen (r : R) : 0 < D r := sq_pos_of_pos (norm_pos_iff.mpr (hV r))
  have hFree (r : R) : (volume : Measure (SchurFlagFreeLabel S q r → ℂ)).withDensity (f r) =
      gaussianConstraintFreeMeasure σ (P r) (B r) (q₀ r) := by
    unfold gaussianConstraintFreeMeasure
    let w := ENNReal.ofReal (c ^ Fintype.card (Fin k ⊕ SchurFlagFreeLabel S q r) / D r)
    let μ := (volume : Measure (SchurFlagFreeLabel S q r → ℂ))
    change μ.withDensity (fun y ↦ w * e r y) = w • μ.withDensity (e r)
    exact withDensity_smul (μ := μ) w (he r)
  have hfin (r : R) : IsFiniteMeasure (volume.withDensity (f r)) := by
    rw [hFree]
    refine (Measure.isFiniteMeasure_map_iff (hG r).aemeasurable).mp ?_
    rw [map_gaussianConstraintFreeMeasure hσ (P r) (B r) (hV r) (q₀ r)]
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top (measure_lt_top _ _)⟩
  have hPi : Measure.pi (fun r ↦ gaussianConstraintFreeMeasure σ (P r) (B r) (q₀ r)) =
      volume.withDensity (fun b : SchurFlagFreeRows S q ↦ ∏ r, f r (b r)) := by
    simp_rw [← hFree]
    exact pi_eq_withDensity_dependent_prod f hf (fun r ↦ by let _ := hfin r; infer_instance)
  have hgraph (b : SchurFlagFreeRows S q) : schurFlagGaussianGraphRows S q V A b = g b :=
    funext (schurFlagGaussianGraphRows_eq S q V A b)
  have hWg (b : SchurFlagFreeRows S q) :
      (ENNReal.ofReal d)⁻¹ * schurFlagSplitDensity S q W
        (schurFlagPivotCoordinates k m (schurFlagSolvePivots a V A (U b)),b) =
        ∏ r, f r (b r) := by
    rw [schurFlagSplitDensity_graph S q W V A b]
    change (ENNReal.ofReal (∏ r : R, D r))⁻¹ *
      (∏ r : R, ∏ j : Fin k ⊕ SchurFlagFreeLabel S q r,
        entryDensity W (schurFlagGaussianGraphRows S q V A b r j)) = _
    have hdInv : (∏ r : R, ENNReal.ofReal (D r))⁻¹ = ∏ r : R, (ENNReal.ofReal (D r))⁻¹ :=
      ENNReal.prod_inv_distrib (fun _ _ _ j _ ↦ Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ (hDen r).le),hdInv,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r _
    rw [hgraph b,prod_entryDensity_eq_radial hW]
    change (ENNReal.ofReal (D r))⁻¹ * ENNReal.ofReal (c ^ Fintype.card (Fin k ⊕ SchurFlagFreeLabel S q r) *
      Real.exp (-directionLengthSq (G r (b r)) / (2 * (σ : ℝ)))) = f r (b r)
    unfold f e
    rw [ENNReal.ofReal_div_of_pos (hDen r),ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ Fintype.card
      (Fin k ⊕ SchurFlagFreeLabel S q r))]
    rw [div_eq_mul_inv]
    ac_rfl
  have hMap := map_gaussianConstraintFreeMeasures hσ P B hV q₀
  dsimp only at hMap
  have hCov (r : R) : P r * B r = schurFlagFreeRowAction S q V r := by
    change P r * ((P r)⁻¹ * schurFlagFreeRowAction S q V r) = _
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hV r)),Matrix.one_mul]
  have hFactors : (∏ r, gaussianConstraintRowDensity σ (constraintPivotMatrix (P r) (P r * B r)) (q₀ r)) =
      schurFlagRowConstraintDensity S q σ V A := by
    unfold schurFlagRowConstraintDensity
    apply Finset.prod_congr rfl
    intro r _
    rw [hCov r]
  let ρ (b : SchurFlagFreeRows S q) := ∏ r, f r (b r)
  have hρ : Measurable ρ :=
    Finset.measurable_fun_prod _ (fun r _ ↦ (hf r).comp (measurable_pi_apply r))
  let μ := Measure.pi (fun r ↦ gaussianConstraintFreeMeasure σ (P r) (B r) (q₀ r))
  have hMap' : μ.map g = schurFlagRowConstraintDensity S q σ V A •
      schurFlagRowRegression S q (σ := σ) V A := by
    change μ.map (fun b r ↦ G r (b r)) = _
    dsimp only [μ,G]
    rw [hMap,hFactors]
    rfl
  simp_rw [hWg,hgraph]
  calc
    _ = ∫⁻ b, (ρ * (F ∘ g)) b := rfl
    _ = ∫⁻ b, (F ∘ g) b ∂volume.withDensity ρ :=
      (lintegral_withDensity_eq_lintegral_mul volume hρ (hF.comp hg)).symm
    _ = ∫⁻ x, F x ∂μ.map g := by
      rw [← show μ = volume.withDensity ρ from hPi,lintegral_map hF hg]
      rfl
    _ = _ := by rw [hMap',lintegral_smul_measure,smul_eq_mul]

end NHBandPoisson
