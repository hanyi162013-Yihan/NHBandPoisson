module

public import NHBandPoisson.CrossoverArcCompanionDensity
public import NHBandPoisson.CrossoverArcSpatialBorderDuality

/-! The positive prelimit companion density can be evaluated by the
mixed-complement Gaussian dual determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

def crossoverArcOutputFrame (v : R→ℂ) : U :=
  if hv : v=0 then 1 else (exists_crossoverArcOutputFrame v hv).choose

theorem crossoverArcOutputFrame_scaled_column (v : R→ℂ) :
    v=(Real.sqrt (∑ i : R,‖v i‖^2):ℂ) • (crossoverArcOutputFrame v).val.col (Sum.inl 0) := by
  by_cases hv : v=0
  · simp [hv]
  · unfold crossoverArcOutputFrame
    rw [dif_neg hv]
    exact (exists_crossoverArcOutputFrame v hv).choose_spec

def crossoverArcSpatialDualBorderMoment
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : R→ℂ) (u : U) (r : R→ℂ) : ℝ≥0∞ :=
  let v := crossoverArcOutputFrame r
  let c := Real.sqrt (∑ i : R,‖r i‖^2)
  let Q := schurFlagUnitaryColumns u
  let L := schurFlagComplementColumns v
  let H := schurFlagComplementColumns u
  let D := Lᴴ*(Matrix.diagonal a*crossoverRankOneRegressedMatrix d q 1 u 0-Matrix.diagonal z)*H
  let P := schurFlagRingNormalizedProjection d
  let E (i : J) := Lᴴ*schurFlagBlockProjection (fun s ↦ (d s).1) i*L
  let B (i : J) := flagComplementCovariance (P i) Q H
  ENNReal.ofReal (c^2*(∫ ξ : J × (Fin 1 × Fin 1)→ℂ,
    (ginibreDualityFlavorCovarianceMatrix D (fun _ ↦ 0) E B ξ).det
    ∂Measure.pi (fun _ : J × (Fin 1 × Fin 1) ↦ circularGaussian (2*(((1+k:ℕ):ℝ≥0)))⁻¹)).re)

set_option maxHeartbeats 1900000 in
theorem crossoverArcSpatialBorderSquaredMoment_eq_duality
    (d : (Fin 1⊕Fin m)≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a z : R→ℂ) (u : U) (r : R→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0) :
    crossoverArcSpatialBorderSquaredMoment d q (6*(((1+k:ℕ):ℝ≥0)))⁻¹ a z u r=
      crossoverArcSpatialDualBorderMoment d q a z u r := by
  let v := crossoverArcOutputFrame r
  let c := Real.sqrt (∑ i : R,‖r i‖^2)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let ν := schurFlagRegressionSampleLaw (schurFlagReindexedRingSupport d) q γ
  have hr : r=(c:ℂ) • v.val.col (Sum.inl 0) := crossoverArcOutputFrame_scaled_column r
  have h := integral_crossoverRankOneSpatialBorder_sq_eq_mixedDuality d q a z u v (c:ℂ) hu
  dsimp only at h
  rw [← hr,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hT := integral_crossoverRankOneSpatialBorder_mul_conj d q γ a z z u r r
  simp only [Complex.mul_conj',← Complex.ofReal_pow] at hT
  have hDual := congrArg (fun t : ℂ ↦ ENNReal.ofReal t.re) (hT.symm.trans h)
  unfold crossoverArcSpatialBorderSquaredMoment crossoverArcSpatialDualBorderMoment
  simpa only [Complex.re_ofReal_mul] using hDual

theorem crossoverRingArcSpatialCompanionDensity_eq_dual
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) (ε z w : ℂ) (b : ℂ→ℂ) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    let β := crossoverRingArcSpatialSite A a ε z ∘ d
    let B (i : R) := β i+(ε*w)*(if (d i).1∈A then 1 else 0)
    let V (u : U) (i : R) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
    crossoverRingArcSpatialCompanionDensity h hm A a ε z w b=
      ENNReal.ofReal (‖ε‖^2)*ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
        ∫⁻ u : U,crossoverArcSchurSpatialPinDensity d q γ β u*
          (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
            crossoverArcSpatialDualBorderMoment d q β B u (V u))
        ∂complexUnitaryHaar R := by
  intro d S q γ β B V
  unfold crossoverRingArcSpatialCompanionDensity
  refine congrArg (fun e : ℝ≥0∞ ↦ ENNReal.ofReal (‖ε‖^2)*
    ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*e) ?_
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  change crossoverArcSchurSpatialPinDensity d q γ β u*
    (ENNReal.ofReal (‖Complex.exp (-w*conj (b z))‖^2)*
      crossoverArcSpatialBorderSquaredMoment d q γ β B u (V u))=_
  rw [crossoverArcSpatialBorderSquaredMoment_eq_duality d q β B u (V u) hu]

end NHBandPoisson
