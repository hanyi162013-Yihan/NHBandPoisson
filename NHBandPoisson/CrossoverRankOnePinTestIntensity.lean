module

public import NHBandPoisson.CrossoverRankOneSpectralDensity

/-! The finite two-source Schur intensity keeps the eigenvalue
constraint at the pin and evaluates the Jacobian at the test energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ENNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "M" => Matrix (Fin m) (Fin m) ℂ

def crossoverRankOnePinTestDetMoment (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : ℂ) (u : U) : ℝ≥0∞ :=
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let Q := schurFlagUnitaryColumns u
  let A := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  ∫⁻ x,schurFlagUnitaryComplementDetWeight u (fun _ ↦ z)
    (schurFlagSplitRowsMatrix S q (schurFlagIntrinsicRegressionMap S q (Q,A) x))
      ∂schurFlagRegressionSampleLaw S q σ

def crossoverRankOnePinTestWeight (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : ℂ) (u : U) : ℝ≥0∞ :=
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let Q := schurFlagUnitaryColumns u
  let A := schurFlagUpperOfSpectral (fun _ ↦ a) 0
  schurFlagRowConstraintDensity S q σ Q A * crossoverRankOnePinTestDetMoment d q a z u

def crossoverRankOnePinTestIntensity (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
    ∫⁻ u,crossoverRankOnePinTestWeight d q a z u ∂complexUnitaryHaar R

theorem crossoverRankOnePinTestWeight_self (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (u : U) :
    crossoverRankOnePinTestWeight d q a a u=crossoverRankOneHaarProfileWeight d q a u := rfl

theorem crossoverRankOnePinTestIntensity_self (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    crossoverRankOnePinTestIntensity d q a a =
      schurFlagHaarPhysicalDensity (schurFlagReindexedRingSupport d) q
        (6*(((1+k:ℕ):ℝ≥0)))⁻¹ (fun _ ↦ a) := by
  rw [schurFlagHaarPhysicalDensity_rankOne_eq_lintegral]
  rfl

theorem toReal_crossoverRankOnePinTestIntensity_self (l k : ℕ) (a : ℂ) :
    let d := crossoverRankOneRingLayout l k
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    (crossoverRankOnePinTestIntensity d q a a).toReal=crossoverRankOneSpectralDensity l k a := by
  intro d q
  rw [crossoverRankOnePinTestIntensity_self]
  rfl

theorem crossoverRankOnePinTestDetMoment_ne_top (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : ℂ) (u : U)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det≠0) :
    crossoverRankOnePinTestDetMoment d q a z u≠⊤ := by
  let A := schurFlagUpperOfSpectral (fun _ ↦ a) (0:FlagLowerEntry 1→ℂ)
  let Q := schurFlagUnitaryColumns u
  let α := schurFlagRingSchurCost d Q A
  let β := α+‖z‖^2
  let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  have hW : 0<1+k := by omega
  have hα : 0≤α := by
    have h := trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW Q A
      (schurFlagUnitaryColumns_gram u) hV
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq] at h
    exact (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans h
  have hβ₀ : 0≤β := add_nonneg hα (sq_nonneg _)
  have hβ : α≤β := le_add_of_nonneg_right (sq_nonneg _)
  have hz : ‖z‖^2≤β := le_add_of_nonneg_left hα
  have h := lintegral_schurFlagRegressionComplementDetWeight_le_poly d q hW σ u A
    (fun _ ↦ z) hV hβ₀ hβ (fun _ ↦ hz)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (schurFlagComplementGaussianMoment_ne_top _ q σ) ENNReal.ofReal_ne_top) h

set_option maxHeartbeats 1100000 in
theorem toReal_crossoverRankOnePinTestDetMoment_eq_integral (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : ℂ) (u : U)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det≠0) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let A := schurFlagUpperOfSpectral (fun _ ↦ a) 0
    let V := schurFlagComplementColumns u
    let B (x : SchurFlagSplitRows S q) :=
      Vᴴ*schurFlagSplitRowsMatrix S q
        (schurFlagIntrinsicRegressionMap S q (schurFlagUnitaryColumns u,A) x)*V
    (crossoverRankOnePinTestDetMoment d q a z u).toReal =
      ∫ x,‖(B x-z • (1:M)).det‖^2 ∂schurFlagRegressionSampleLaw S q σ := by
  intro S σ A V B
  let f (x : SchurFlagSplitRows S q) := ‖(B x-z • (1:M)).det‖^2
  let μ := schurFlagRegressionSampleLaw S q σ
  have hF : Measurable f := by
    have hX := (measurable_schurFlagSplitRowsMatrix S q).comp
      ((measurable_schurFlagIntrinsicRegressionMap S q).comp
        ((measurable_const (a:=(schurFlagUnitaryColumns u,A))).prodMk measurable_id))
    have hC : Continuous (fun X : Matrix R R ℂ ↦ ‖(Vᴴ*X*V-z • (1:M)).det‖^2) :=
      ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).sub
        continuous_const).matrix_det.norm).pow _
    exact hC.measurable.comp hX
  have hNonneg : ∀ᵐ x ∂μ, 0≤f x := ae_of_all _ fun _ ↦ sq_nonneg _
  have hE : crossoverRankOnePinTestDetMoment d q a z u=∫⁻ x,ENNReal.ofReal (f x) ∂μ := by
    unfold crossoverRankOnePinTestDetMoment
    apply lintegral_congr
    intro x
    simp only [schurFlagUnitaryComplementDetWeight,Fin.prod_univ_one,schurFlagComplementColumns_compress]
    rfl
  have hInt : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hNonneg).mp
    (hE ▸ crossoverRankOnePinTestDetMoment_ne_top d q a z u hV)
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)]

end NHBandPoisson
