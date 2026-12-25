module

public import NHBandPoisson.GinibreSoftRetainedGramTangent
public import NHBandPoisson.GinibrePositiveGramExclusion

/-! The errors from the positive Gram chart and smooth radial-angular
restriction add at the scale of the original Schur density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "V" => FlagLowerEntry (k+1)→ℂ
local notation "R" => F⊕Fin m
local notation "G" => ComplexUnitary F
local notation "Ω" => (J→M)×(J→G)

def ginibreSchurHaarSoftGramError (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (q r : ℝ) (D : Set M) (χ : (J→G)→ℝ) : ℝ≥0∞ := by
  classical
  let W := k+1+n
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  exact ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1))*
    ∫⁻ u : ComplexUnitary R,(∫⁻ v : V,
      schurFlagRowConstraintDensity S p σ (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)*
      ‖((schurFlagHaarDetMoment S p σ u z v).toReal:ℂ)-
        (if B u∈ginibreGramIncrementChart k l r then
          ginibreSchurGramSoftRetainedMoment z q D n χ (B u) v else 0)‖ₑ)
        ∂complexUnitaryHaar R

set_option maxHeartbeats 7200000 in
theorem ginibreSchurHaarSoftGramError_le
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hL : 3≤l+1) (z : F→ℂ) (q r θ : ℝ) {D : Set M} (hD : MeasurableSet D)
    (χ : (J→G)→ℝ) (hχ : Measurable χ) (hχI : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hOne : ∀ Y∉ginibreAngularFieldFailure θ,χ Y=1)
    (hInt : let W : ℝ := ((k+1+n:ℕ):ℝ)
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
      let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
      ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : V,
        Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
          (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
          (μ.prod ν)) :
    ginibreSchurHaarSoftGramError d p z q r D χ≤
      ginibreSchurOutsideSiteHaarMass d p z (ginibreRingCanonicalAmplitude d)
        (ginibreRingCanonicalComplement d) q θ 0 D+
      ginibreSchurHaarOutsideGramChart d p z r := by
  classical
  let W := k+1+n
  let S := schurFlagReindexedRingSupport d
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let ν := complexUnitaryHaar R
  let B (u : ComplexUnitary R) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let C := ginibreGramIncrementChart k l r
  let A := B ⁻¹' C
  let K := ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1))
  let ρ (u : ComplexUnitary R) (v : V) :=
    schurFlagRowConstraintDensity S p σ (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)
  let D₀ (u : ComplexUnitary R) (v : V) := schurFlagHaarDetMoment S p σ u z v
  let D₁ (u : ComplexUnitary R) (v : V) :=
    if u∈A then ginibreSchurGramSoftRetainedMoment z q D n χ (B u) v else 0
  let f (u : ComplexUnitary R) := ∫⁻ v,ρ u v*‖((D₀ u v).toReal:ℂ)-D₁ u v‖ₑ
  have hW : 0<W := by unfold W; omega
  have hCol : Continuous (schurFlagUnitaryColumns (k:=k+1) (m:=m)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply (Sum.inl j)).comp ((continuous_apply i).comp continuous_subtype_val)
  have hA : MeasurableSet A :=
    ((measurable_schurFlagRingBlockMass_field d).comp hCol.measurable)
      (measurableSet_ginibreGramIncrementChart r)
  have hLeft : ginibreSchurHaarSoftGramError d p z q r D χ=
      K*((∫⁻ u in A,f u ∂ν)+(∫⁻ u in Aᶜ,f u ∂ν)) := by
    rw [lintegral_add_compl f hA]
    rfl
  rw [hLeft,mul_add]
  apply add_le_add
  · unfold ginibreSchurOutsideSiteHaarMass
    apply mul_le_mul' le_rfl
    let g (u : ComplexUnitary R) := ∫⁻ v,ρ u v*
      ginibreRingRedistributedOutsideSiteIntegral z (schurFlagUpperOfSpectral z v)
        (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) q θ D n
    have hMain : ∀ᵐ u ∂ν.restrict A,f u≤g u := by
      have hMem := ae_restrict_mem (μ:=ν) hA
      have hMass := ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n)
      have hPivot := ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ p)
      filter_upwards [hMem,ae_mono Measure.restrict_le_self hMass,
        ae_mono Measure.restrict_le_self hPivot,ae_mono Measure.restrict_le_self hInt] with u hu hM hP hI
      apply lintegral_mono
      intro v
      apply mul_le_mul' le_rfl
      rw [show D₁ u v=ginibreSchurGramSoftRetainedMoment z q D n χ (B u) v from ite_eq_left hu]
      exact enorm_schurFlagHaarDetMoment_sub_soft_retained_le d p hW u hM hP z v q θ hD χ hχ hχI hOne (hI v)
    refine (lintegral_mono_ae hMain).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    apply lintegral_mono_ae
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n)] with u hu
    rw [ite_eq_left (schurFlagRingFrameAction_nonneg hL d _ hu)]
  · unfold ginibreSchurHaarOutsideGramChart
    apply mul_le_mul' le_rfl
    rw [← lintegral_indicator hA.compl]
    apply lintegral_mono
    intro u
    by_cases hu : u∈A
    · rw [indicator_of_notMem (show u∉Aᶜ from not_not_intro hu)]
      exact bot_le
    · rw [indicator_of_mem (show u∈Aᶜ from hu)]
      dsimp only
      rw [ite_eq_left (show B u∉C from hu)]
      apply lintegral_mono
      intro v
      change ρ u v*‖((D₀ u v).toReal:ℂ)-D₁ u v‖ₑ≤ρ u v*D₀ u v
      rw [show D₁ u v=0 from ite_eq_right hu,sub_zero,← ofReal_norm,
        Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
      apply mul_le_mul' le_rfl
      by_cases htop : D₀ u v=⊤
      · simp [htop]
      · rw [ENNReal.ofReal_toReal htop]

end NHBandPoisson
