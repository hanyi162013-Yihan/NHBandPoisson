module

public import NHBandPoisson.CrossoverRankOnePinTestWindings
public import NHBandPoisson.CrossoverRankOneSchurIntensity
public import NHBandPoisson.CrossoverRankOneMixedSchurFreeCoordinates

/-! The mixed Schur intensity equals the full pinned winding integral
with the same finite pin normalization as the one-point intensity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l→ℝ
local notation "R" => Fin 1⊕Fin m
local notation "A" => ComplexUnitary R

def crossoverRankOneMixedSchurWindingMoment (k : ℕ) (a z : ℂ) (s : J→ℝ) : ℂ :=
  ((2*Real.pi)⁻¹)^l * ∑ j ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∫ y in crossoverRankOneOpenWindingChart j,
      crossoverRankOneMixedSignedRadialIntegral k a z
        (fun i : Fin l ↦ logMassIncrements (Real.log ∘ s) i.castSucc)
        (crossoverRankOneRealWindingArray j y)

theorem measurable_crossoverRankOneMixedSchurWindingMoment (hl : 3≤l+1) (k : ℕ) (a z : ℂ) :
    Measurable (crossoverRankOneMixedSchurWindingMoment (l:=l) k a z) := by
  have hB : Measurable (fun p : (J→ℝ)×V ↦ fun i : Fin l ↦ logMassIncrements (Real.log ∘ p.1) i.castSucc) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Real.measurable_log.comp ((measurable_pi_apply _).comp measurable_fst)).sub
      (Real.measurable_log.comp ((measurable_pi_apply i.castSucc).comp measurable_fst))
  unfold crossoverRankOneMixedSchurWindingMoment
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  have hy : Measurable (fun p : (J→ℝ)×V ↦ crossoverRankOneRealWindingArray (l:=l) j p.2) :=
    (continuous_crossoverRankOneRealWindingArray (l:=l) j).measurable.comp measurable_snd
  have h := measurable_crossoverRankOneMixedSignedRadialIntegral hl k a z hB hy
  have hMeas := h.indicator ((measurableSet_crossoverRankOneOpenWindingChart j).preimage measurable_snd)
  have hI := (hMeas.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure V))).measurable
  simpa only [integral_indicator (measurableSet_crossoverRankOneOpenWindingChart j)] using
    (show Measurable (fun s : J→ℝ ↦ ∫ y : V, (crossoverRankOneOpenWindingChart j).indicator
      (fun y ↦ crossoverRankOneMixedSignedRadialIntegral k a z
        (fun i : Fin l ↦ logMassIncrements (Real.log ∘ s) i.castSucc)
        (crossoverRankOneRealWindingArray j y)) y) from hI)

theorem coe_toReal_crossoverRankOnePinTestDetMoment_eq_mixedSchurWindingMoment
    (hl : 3≤l+1) (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (u : A)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ i, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) i).det≠0)
    (a z : ℂ) :
    ((crossoverRankOnePinTestDetMoment d q a z u).toReal:ℂ)=
      crossoverRankOneMixedSchurWindingMoment k a z (crossoverRankOneSchurBlockMass d u) := by
  obtain ⟨Q,hQ,hInt⟩ := coe_toReal_crossoverRankOnePinTestDetMoment_eq_mixedWindings hl d q u hMass hV a z
  let b := crossoverRankOneSchurLogIncrements d u
  let x (i : Fin l) := b i.castSucc
  have hb : crossoverRankOneFreeArray x=b := fin_snoc_free_eq_of_zero_sum b (sum_logMassIncrements _)
  rw [hInt]
  unfold crossoverRankOneMixedSchurWindingMoment
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let Y := crossoverRankOneRealWindingArray j y
  have hY : (∑ i,Y i)=2*Real.pi*(j:ℝ) := sum_crossoverRankOneRealWindingArray j y
  have h := crossoverRankOneMixedSignedRadialIntegral_eq_integral k a z x Y j hY Q (hb.symm ▸ hQ)
  rw [hb] at h
  exact h.symm

set_option maxHeartbeats 3300000 in
theorem crossoverRankOnePinTestIntensity_eq_pinned_mixed
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hl : 3≤l+1) (d : R≃Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a z : ℂ)
    (ha : δ≤1-‖a‖^2)
    (hPrincipal : ∀ j ∈ crossoverRankOneAdmissibleWindings (l+1),
      Integrable ((crossoverPinnedRankOnePrincipalChart (l:=l) j).indicator
        (crossoverPinnedRankOneMixedSignedTest j k a z)) volume) :
    let N := (k+1)*(l+1)
    crossoverRankOnePinTestIntensity d q a z≠⊤ ∧
    ((crossoverRankOnePinTestIntensity d q a z).toReal:ℂ)=
      ((N:ℝ)/Real.pi:ℝ) *
        ((∑ j ∈ crossoverRankOneAdmissibleWindings (l+1), ∫ v : Fin l→ℝ×ℝ,
          (crossoverPinnedRankOnePrincipalChart j).indicator
            (crossoverPinnedRankOneMixedSignedTest j k a z) v) /
              (crossoverRankOnePhysicalNormalization l k a:ℂ)) := by
  intro N
  let C := (crossoverRankOneSchurConstraintConstant k l a).toReal
  let B : ℂ := ((2*Real.pi)⁻¹)^l
  let s := crossoverRankOneSchurBlockMass d
  let T := normalizeCoordinateWeights (W:=l+1) ∘ pinnedProfileMass (k:=l)
  let W (x : J→ℝ) := crossoverRankOneConstraintDensity k a x
  let G (x : J→ℝ) := ((W x).toReal:ℂ)*crossoverRankOneMixedSchurWindingMoment k a z x
  let J₀ := crossoverRankOneAdmissibleWindings (l+1)
  let F (w : V) := ∑ j ∈ J₀,crossoverRankOneMixedFreeWindingTest j k a z w
  let f := ringFreeIncrements ∘ pinnedIncrementEquiv l
  let μ := complexUnitaryHaar R
  let μ₀ := (volume : Measure V).withDensity (pinnedGammaProfileDensity k l)
  have hT : Measurable T := (measurable_normalizeCoordinateWeights _).comp continuous_pinnedProfileMass.measurable
  have hG : Measurable G := (Complex.continuous_ofReal.measurable.comp
    (measurable_crossoverRankOneConstraintDensity k l a).ennreal_toReal).mul
      (measurable_crossoverRankOneMixedSchurWindingMoment hl k a z)
  have hFj (j : ℤ) (hj : j∈J₀) :=
    integrable_integral_crossoverRankOneMixedPrincipal_freeWinding (by omega : 0<l) j k a z (hPrincipal j hj)
  have hF : Integrable F volume := integrable_finsetSum _ (fun j hj ↦ (hFj j hj).1)
  have hD (x : V) : pinnedGammaProfileDensity k l x<⊤ := by
    unfold pinnedGammaProfileDensity
    apply ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ (by simp)) ENNReal.ofReal_lt_top
    exact ENNReal.pow_lt_top (by simp [Nat.factorial_pos])
  have hEq (x : V) : (pinnedGammaProfileDensity k l x).toReal • G (T x) = (C:ℂ)*B*F (f x) := by
    have hNorm : logMassIncrements (Real.log ∘ T x)=(pinnedIncrementEquiv l x).val :=
      logMassIncrements_normalized_pinnedProfileMass x
    have hx : (fun i : Fin l ↦ logMassIncrements (Real.log ∘ T x) i.castSucc)=f x := by
      rw [hNorm]
      rfl
    have hFree : crossoverRankOneFreeArray (f x)=(pinnedIncrementEquiv l x).val :=
      crossoverRankOneFreeArray_ringFreeIncrements _
    have hWeight := congrArg ENNReal.toReal (pinnedGammaProfileDensity_mul_crossoverRankOneConstraintDensity k a x)
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hWeight
    have hWgt : (pinnedGammaProfileDensity k l x).toReal*(W (T x)).toReal =
        C*Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) (pinnedIncrementEquiv l x).val) := by
      simpa only [C,W,T,Function.comp_apply,crossoverRankOneSchurConstraintConstant,ENNReal.toReal_mul,mul_assoc]
        using hWeight
    unfold G
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,hWgt,Complex.ofReal_mul]
    unfold crossoverRankOneMixedSchurWindingMoment F crossoverRankOneMixedFreeWindingTest
    simp only [hx,hFree,← Finset.mul_sum]
    unfold B J₀
    ac_rfl
  have hm := measurePreserving_ringFreeIncrements_pinned l
  have hFi : Integrable (F ∘ f) (volume : Measure V) := hm.integrable_comp_of_integrable hF
  have hInt : Integrable (G ∘ T) μ₀ := by
    apply (integrable_withDensity_iff_integrable_smul' (measurable_pinnedGammaProfileDensity k l)
      (ae_of_all _ hD)).mpr
    exact (hFi.const_mul ((C:ℂ)*B)).congr (ae_of_all _ fun x ↦ (hEq x).symm)
  have hs := measurable_crossoverRankOneSchurBlockMass d
  have hLaw := map_crossoverRankOneSchurBlockMass_eq_pinned d
  have hGH : Integrable (G ∘ s) μ := by
    apply (integrable_map_measure hG.aestronglyMeasurable hs.aemeasurable).mp
    rw [hLaw]
    exact (integrable_map_measure hG.aestronglyMeasurable hT.aemeasurable).mpr hInt
  let h := crossoverRankOnePinTestWeight d q a z
  have hAe : ∀ᵐ u ∂μ, h u=ENNReal.ofReal (G (s u)).re ∧ ((h u).toReal:ℂ)=G (s u) := by
    filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding _ q),
      ae_schurFlagRingBlockMass_posDef d (by omega) (by omega)] with u hV hMass
    have hK := schurFlagRowConstraintDensity_rankOne_eq hl d q u hMass hV a
    unfold h crossoverRankOnePinTestWeight
    simp only [schurFlagUpperOfSpectral_rankOne]
    rw [show a • (1:Matrix (Fin 1) (Fin 1) ℂ)=crossoverRankOneScalarMatrix a from rfl,hK]
    have hM := coe_toReal_crossoverRankOnePinTestDetMoment_eq_mixedSchurWindingMoment hl d q u hMass hV a z
    have hTop : W (s u)*crossoverRankOnePinTestDetMoment d q a z u≠⊤ :=
      ENNReal.mul_ne_top (by unfold W crossoverRankOneConstraintDensity; exact ENNReal.ofReal_ne_top)
        (crossoverRankOnePinTestDetMoment_ne_top d q a z u hV)
    have hE : ((W (s u)*crossoverRankOnePinTestDetMoment d q a z u).toReal:ℂ)=G (s u) := by
      rw [ENNReal.toReal_mul,Complex.ofReal_mul,hM]
    exact ⟨by rw [← hE,Complex.ofReal_re,ENNReal.ofReal_toReal hTop],hE⟩
  have hReal : Integrable (fun u ↦ (G (s u)).re) μ := Complex.reCLM.integrable_comp hGH
  have hPos : ∀ᵐ u ∂μ, 0≤(G (s u)).re := hAe.mono fun u hu ↦ by rw [← hu.2,Complex.ofReal_re]; exact ENNReal.toReal_nonneg
  have hCpl : (fun u ↦ ((G (s u)).re:ℂ))=ᵐ[μ] (G ∘ s) := hAe.mono fun u hu ↦ by
    change ((G (s u)).re:ℂ)=G (s u)
    rw [← hu.2,Complex.ofReal_re]
  have hL : (∫⁻ u,h u ∂μ)=ENNReal.ofReal (∫ u,(G (s u)).re ∂μ) := by
    rw [lintegral_congr_ae (hAe.mono fun _ hu ↦ hu.1),
      ← ofReal_integral_eq_lintegral_ofReal hReal hPos]
  have hV₀ : 0≤schurFlagReferenceVolumeFactor (1+m) 1 := by unfold schurFlagReferenceVolumeFactor; positivity
  refine ⟨?_,?_⟩
  · unfold crossoverRankOnePinTestIntensity
    change ENNReal.ofReal _*(∫⁻ u,h u ∂μ)≠⊤
    rw [hL]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold crossoverRankOnePinTestIntensity
  change ((ENNReal.ofReal _*(∫⁻ u,h u ∂μ)).toReal:ℂ)=_
  rw [hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal hV₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos),Complex.ofReal_mul,← integral_complex_ofReal,
    integral_congr_ae hCpl]
  have hMap : (∫ u,(G ∘ s) u ∂μ)=(∫ x,(G ∘ T) x ∂μ₀) := by
    change (∫ u,G (s u) ∂μ)=(∫ x,G (T x) ∂μ₀)
    rw [← integral_map (μ:=μ) hs.aemeasurable hG.aestronglyMeasurable]
    change (∫ t,G t ∂(complexUnitaryHaar R).map (crossoverRankOneSchurBlockMass d))=_
    rw [hLaw]
    exact integral_map (μ:=μ₀) hT.aemeasurable hG.aestronglyMeasurable
  rw [hMap]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_pinnedGammaProfileDensity k l) (ae_of_all _ hD)]
  simp_rw [Function.comp_apply,hEq]
  rw [integral_const_mul]
  have hFM : AEStronglyMeasurable F (Measure.map f volume) := hm.map_eq.symm ▸ hF.aestronglyMeasurable
  have hFmap : (∫ x,F (f x))=∫ x,F x := by
    rw [← integral_map hm.measurable.aemeasurable hFM,hm.map_eq]
  rw [hFmap]
  unfold F
  rw [integral_finsetSum _ (fun j hj ↦ (hFj j hj).1)]
  have hSum : (∑ j ∈ J₀,∫ x : V,crossoverRankOneMixedFreeWindingTest j k a z x)=
      ∑ j ∈ J₀,∫ v : Fin l→ℝ×ℝ,(crossoverPinnedRankOnePrincipalChart j).indicator
        (crossoverPinnedRankOneMixedSignedTest j k a z) v :=
    Finset.sum_congr rfl fun j hj ↦ (hFj j hj).2.symm
  rw [hSum]
  have hsN : 1+m=N := by
    have hd := Fintype.card_congr d
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Site] at hd
    unfold N
    rw [Nat.add_comm k 1,Nat.mul_comm (1+k) (l+1)]
    exact hd
  have hPosN := crossoverRankOnePhysicalNormalization_pos hδ hδ₁ l k a ha
  have hSchur := congrArg Complex.ofReal
    (schurFlagReferenceVolumeFactor_mul_crossoverRankOneNormalization hδ hδ₁ l k a ha)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hSchur
  change (schurFlagReferenceVolumeFactor N 1:ℂ)*(B*(C:ℂ)*(crossoverRankOnePhysicalNormalization l k a:ℂ))=
    (((N:ℝ)/Real.pi:ℝ):ℂ) at hSchur
  rw [hsN,← hSchur]
  field_simp [Complex.ofReal_ne_zero.mpr hPosN.ne']
  ring

end NHBandPoisson
