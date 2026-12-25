module

public import NHBandPoisson.CrossoverRankOneSchurFreeCoordinates
public import NHBandPoisson.SchurFlagHaarBlockRank
public import NHBandPoisson.OpenKernelAlignedIncrementLaw

/-! The full scalar pinned integral, including its finite normalization,
is the rank-one Haar regression integral with a profile mark. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "X" => Fin l → ℝ
local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneSchurLogProfile (s : J → ℝ) : P :=
  unitIntervalNormalizedExponentialPath 1 (ringIncrementPathReadout (l+1) 1
    ⟨logMassIncrements (Real.log ∘ s),sum_logMassIncrements _⟩)

theorem measurable_crossoverRankOneSchurLogProfile (l : ℕ) :
    Measurable (crossoverRankOneSchurLogProfile (l:=l)) := by
  let T (s : Fin (l+1) → ℝ) := logMassIncrements (Real.log ∘ s)
  have hT : Measurable T := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Real.measurable_log.comp (measurable_pi_apply _)).sub
      (Real.measurable_log.comp (measurable_pi_apply i))
  exact ((continuous_unitIntervalNormalizedExponentialPath 1).comp
    (continuous_ringIncrementPathReadout (l+1) 1)).measurable.comp (hT.subtype_mk)

def crossoverRankOneSchurWindingMoment (k : ℕ) (a : ℂ) (s : J → ℝ) : ℂ :=
  ((2*Real.pi)⁻¹)^l * ∑ j ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∫ y in crossoverRankOneOpenWindingChart j,
      crossoverRankOneSignedRadialIntegral k a (logMassIncrements (Real.log ∘ s))
        (crossoverRankOneRealWindingArray j y)

private theorem measurable_crossoverRankOneSchurWindingMoment (hL : 3≤l+1) (k : ℕ) (a : ℂ) :
    Measurable (crossoverRankOneSchurWindingMoment (l:=l) k a) := by
  have hb : Measurable (fun p : (J → ℝ) × X ↦ logMassIncrements (Real.log ∘ p.1)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Real.measurable_log.comp ((measurable_pi_apply _).comp measurable_fst)).sub
      (Real.measurable_log.comp ((measurable_pi_apply i).comp measurable_fst))
  unfold crossoverRankOneSchurWindingMoment
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  have hy : Measurable (fun p : (J → ℝ) × X ↦ crossoverRankOneRealWindingArray j p.2) :=
    (continuous_crossoverRankOneRealWindingArray (l:=l) j).measurable.comp measurable_snd
  have h := measurable_crossoverRankOneSignedRadialIntegral hL hb hy k a
  have hMeas := h.indicator ((measurableSet_crossoverRankOneOpenWindingChart j).preimage measurable_snd)
  have hI := (hMeas.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure X))).measurable
  simpa only [integral_indicator (measurableSet_crossoverRankOneOpenWindingChart j)] using
    (show Measurable (fun s : J → ℝ ↦ ∫ y : X, (crossoverRankOneOpenWindingChart j).indicator
      (fun y ↦ crossoverRankOneSignedRadialIntegral k a (logMassIncrements (Real.log ∘ s))
        (crossoverRankOneRealWindingArray j y)) y) from hI)

def crossoverRankOneSchurConstraintConstant (k n : ℕ) (a : ℂ) : ℝ≥0∞ :=
  let N := (k+1)*(n+1)
  (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(n+1) * ((((N-1).factorial : ℕ) : ℝ≥0∞)) *
    ENNReal.ofReal (((k+1:ℝ)/Real.pi)^N * Real.exp (-(N:ℝ)*‖a‖^2))

theorem map_crossoverRankOneSchurBlockMass_eq_pinned (d : R ≃ Site (1+k) (l+1)) :
    (complexUnitaryHaar R).map (crossoverRankOneSchurBlockMass d) =
      ((volume : Measure X).withDensity (pinnedGammaProfileDensity k l)).map
        (normalizeCoordinateWeights ∘ pinnedProfileMass) := by
  apply Measure.ext_of_lintegral _
  intro H hH
  let T := normalizeCoordinateWeights (W:=l+1) ∘ pinnedProfileMass (k:=l)
  have hT : Measurable T := (measurable_normalizeCoordinateWeights _).comp continuous_pinnedProfileMass.measurable
  rw [lintegral_map hH (measurable_crossoverRankOneSchurBlockMass d),lintegral_map hH hT]
  change _ = ∫⁻ x, (H ∘ T) x ∂(volume : Measure X).withDensity (pinnedGammaProfileDensity k l)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_pinnedGammaProfileDensity k l) (hH.comp hT)]
  exact lintegral_crossoverRankOneSchurBlockMass_eq_pinned d hH

private theorem pinnedGammaProfileDensity_lt_top (k : ℕ) (x : X) :
    pinnedGammaProfileDensity k l x < ⊤ := by
  unfold pinnedGammaProfileDensity
  apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ (by simp)) ENNReal.ofReal_lt_top
  exact ENNReal.pow_lt_top (by simp [Nat.factorial_pos])

def crossoverRankOneHaarProfileIntegral (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (v : FlagLowerEntry 1 → ℂ) (g : P → ℂ) : ℂ :=
  ∫ u, ((schurFlagHaarDividedWeight (schurFlagReindexedRingSupport d) q
    (6*(((1+k:ℕ):ℝ≥0)))⁻¹ u (fun _ ↦ a) v).toReal:ℂ) *
    g (crossoverRankOneSchurLogProfile (crossoverRankOneSchurBlockMass d u)) ∂complexUnitaryHaar R

set_option maxHeartbeats 3000000 in
/-- Multiplying the conditional determinant by the Gaussian constraint
and integrating Haar frames gives the physical pinned winding integral. -/
theorem crossoverRankOneHaarProfileIntegral_eq_pinned (hL : 3≤l+1)
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ)
    (v : FlagLowerEntry 1 → ℂ) {g : P → ℂ} (hg : Measurable g)
    {M ε : ℝ} (hM : 0≤M) (hBd : ∀ p, ‖g p‖≤M)
    (hTop : ∀ (j : ℤ) (D : Finset J),
      (∫⁻ z, crossoverPinnedPhysicalRankOneDefectDensity j ε D k a z) ≠ ⊤)
    (hC : crossoverRankOnePhysicalNormalization l k a ≠ 0) :
    crossoverRankOneHaarProfileIntegral d q a v g =
      (((2*Real.pi)⁻¹)^l * (crossoverRankOneSchurConstraintConstant k l a).toReal *
        crossoverRankOnePhysicalNormalization l k a:ℂ) * crossoverRankOnePinnedWindingIntegral l k a g := by
  let C := (crossoverRankOneSchurConstraintConstant k l a).toReal
  let A : ℂ := ((2*Real.pi)⁻¹)^l
  let s := crossoverRankOneSchurBlockMass d
  let T := normalizeCoordinateWeights (W:=l+1) ∘ pinnedProfileMass (k:=l)
  let B (x : J → ℝ) := (crossoverRankOneConstraintDensity k a x).toReal
  let G (x : J → ℝ) := (B x:ℂ)*crossoverRankOneSchurWindingMoment k a x *
    g (crossoverRankOneSchurLogProfile x)
  have hT : Measurable T := (measurable_normalizeCoordinateWeights _).comp continuous_pinnedProfileMass.measurable
  have hG : Measurable G := by
    have hB := Complex.continuous_ofReal.measurable.comp
      (measurable_crossoverRankOneConstraintDensity k l a).ennreal_toReal
    exact (hB.mul (measurable_crossoverRankOneSchurWindingMoment hL k a)).mul
      (hg.comp (measurable_crossoverRankOneSchurLogProfile l))
  have hG₀ : crossoverRankOneHaarProfileIntegral d q a v g =
      ∫ u, G (s u) ∂complexUnitaryHaar R := by
    unfold crossoverRankOneHaarProfileIntegral
    apply integral_congr_ae
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
      ae_schurFlagRingBlockMass_posDef d (by omega) (by omega)] with u hV hMass
    unfold schurFlagHaarDividedWeight G B crossoverRankOneSchurWindingMoment
    rw [ENNReal.toReal_mul,Complex.ofReal_mul,schurFlagUpperOfSpectral_rankOne,
      show a • (1:Matrix (Fin 1) (Fin 1) ℂ)=crossoverRankOneScalarMatrix a from rfl,
      schurFlagRowConstraintDensity_rankOne_eq hL d q u hMass hV a,
      coe_toReal_crossoverRankOneSchurDetMoment_eq_signedWindings hL d q u hMass hV a v]
    rfl
  rw [hG₀,← integral_map (measurable_crossoverRankOneSchurBlockMass d).aemeasurable hG.aestronglyMeasurable,
    map_crossoverRankOneSchurBlockMass_eq_pinned d,integral_map hT.aemeasurable hG.aestronglyMeasurable]
  change (∫ x, (G ∘ T) x ∂(volume : Measure X).withDensity (pinnedGammaProfileDensity k l))=_
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_pinnedGammaProfileDensity k l)
      (Eventually.of_forall (pinnedGammaProfileDensity_lt_top k)) (G ∘ T)]
  let f := ringFreeIncrements ∘ pinnedIncrementEquiv l
  let F (w : X) := ∑ j ∈ crossoverRankOneAdmissibleWindings (l+1),
    crossoverRankOneFreeWindingTest j k a g w
  have hJ (j : ℤ) := integrable_integral_crossoverRankOnePrincipalTest_freeWinding hL j k a hg hM hBd (hTop j)
  have hF : Integrable F volume := integrable_finsetSum _ (fun j _ ↦ (hJ j).1)
  have heq (x : X) : (pinnedGammaProfileDensity k l x).toReal • G (T x) = (C:ℂ)*A*F (f x) := by
    have hNorm : logMassIncrements (Real.log ∘ T x)=(pinnedIncrementEquiv l x).val :=
      logMassIncrements_normalized_pinnedProfileMass x
    have hFree : crossoverRankOneFreeArray (f x)=(pinnedIncrementEquiv l x).val :=
      crossoverRankOneFreeArray_ringFreeIncrements _
    have hLog : crossoverRankOneSchurLogProfile (T x)=
        unitIntervalNormalizedExponentialPath 1 (crossoverRankOneFreeLogPath (f x)) := by
      unfold crossoverRankOneSchurLogProfile crossoverRankOneFreeLogPath
      congr 2
      exact Subtype.ext (hNorm.trans hFree.symm)
    have hWeight := congrArg ENNReal.toReal (pinnedGammaProfileDensity_mul_crossoverRankOneConstraintDensity k a x)
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hWeight
    have hWgt : (pinnedGammaProfileDensity k l x).toReal * B (T x) =
        C * Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) (pinnedIncrementEquiv l x).val) := by
      simpa only [C,B,T,Function.comp_apply,crossoverRankOneSchurConstraintConstant,ENNReal.toReal_mul,mul_assoc]
        using hWeight
    unfold G
    rw [Complex.real_smul,mul_assoc,mul_assoc,← mul_assoc ((pinnedGammaProfileDensity k l x).toReal:ℂ),
      ← Complex.ofReal_mul,hWgt,Complex.ofReal_mul,hLog]
    unfold crossoverRankOneSchurWindingMoment F
    simp only [hNorm,crossoverRankOneFreeWindingTest,hFree,← Finset.mul_sum,← Finset.sum_mul]
    unfold A
    ac_rfl
  simp_rw [Function.comp_apply,heq]
  rw [integral_const_mul]
  have hm := measurePreserving_ringFreeIncrements_pinned l
  have hFmap : AEStronglyMeasurable F (Measure.map f volume) := hm.map_eq.symm ▸ hF.aestronglyMeasurable
  rw [← integral_map hm.measurable.aemeasurable hFmap,hm.map_eq]
  unfold F crossoverRankOnePinnedWindingIntegral
  rw [integral_finsetSum _ (fun j _ ↦ (hJ j).1)]
  simp_rw [← (hJ _).2]
  have hC₀ : (crossoverRankOnePhysicalNormalization l k a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  rw [← mul_div_assoc,mul_right_comm (A*(C:ℂ)) _ _,mul_div_cancel_right₀ _ hC₀,mul_comm A]

end NHBandPoisson
