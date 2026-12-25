module

public import NHBandPoisson.GinibreConditionalChartRemoval
public import NHBandPoisson.GinibreRetainedCutoffHaar

/-! In the original conditional determinant integral, the same absolute
off-chart envelope bounds removal of the radial and smooth angular cuts. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

theorem enorm_integral_sub_weighted_on_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {B : Set Ω} (hB : MeasurableSet B)
    (χ : Ω→ℝ) (hχ : Measurable χ) (hχI : ∀ x,χ x∈Icc (0:ℝ) 1)
    (hOne : ∀ x∉B,χ x=1) {f : Ω→ℂ} (hf : Integrable f μ) :
    ‖(∫ x,f x ∂μ)-(∫ x,(χ x:ℂ)*f x ∂μ)‖ₑ≤∫⁻ x in B,‖f x‖ₑ ∂μ := by
  let g (x : Ω) := (χ x:ℂ)*f x
  have hg : Integrable g μ := hf.norm.mono'
    ((Complex.measurable_ofReal.comp hχ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hχI _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχI _).2)
  rw [← integral_sub hf hg]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [← lintegral_indicator hB]
  apply lintegral_mono
  intro x
  by_cases hx : x∈B
  · rw [indicator_of_mem hx]
    have he : f x-g x=((1-χ x:ℝ):ℂ)*f x := by
      unfold g
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    change ‖f x-g x‖ₑ≤_
    rw [he,← ofReal_norm,← ofReal_norm (f x),norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (hχI _).2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχI _).1))
  · rw [indicator_of_notMem hx]
    change ‖f x-(χ x:ℂ)*f x‖ₑ≤0
    rw [hOne x hx,Complex.ofReal_one,one_mul,sub_self,enorm_zero]

variable {k l m n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => ComplexUnitary F
local notation "Ω" => (J→M)×(J→U)

set_option maxHeartbeats 4500000 in
theorem enorm_schurFlagHaarDetMoment_sub_soft_retained_le
    (d : R≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0<k+n) (u : ComplexUnitary R)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hPivot : ∀ j,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns u) j).det≠0)
    (z : F→ℂ) (v : FlagLowerEntry k→ℂ) (q θ : ℝ) {B : Set M} (hB : MeasurableSet B)
    (χ : (J→U)→ℝ) (hχ : Measurable χ) (hχI : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (hOne : ∀ Y ∉ ginibreAngularFieldFailure θ,χ Y=1) :
    let W : ℝ≥0 := ((k+n:ℕ):ℝ≥0)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let A := schurFlagUpperOfSpectral z v
    let Q := ginibreRingCanonicalAmplitude d u
    let V := ginibreRingCanonicalComplement d u
    let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q V x.1 x.2 n
    let D : Set Ω := {x | ∀ i,ginibreShiftedRadialField q x.1 i∉B}
    Integrable G (μ.prod ν) →
    ‖((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p (6*W)⁻¹ u z v).toReal:ℂ)
      -(∫ x in D,(χ x.2:ℂ)*G x ∂μ.prod ν)‖ₑ≤
      ginibreRingRedistributedOutsideSiteIntegral z A Q V q θ B n := by
  intro W μ ν A Q V G D hG
  let bad := ginibreRadialAngularRejected (l:=l) q θ B
  let φ := D.indicator (fun x : Ω ↦ χ x.2)
  have hBad : MeasurableSet bad := measurableSet_ginibreRadialAngularRejected q θ hB
  have hD : MeasurableSet D := by
    rw [show D=⋂ i : J,{x : Ω | ginibreShiftedRadialField q x.1 i∉B} by ext x; simp [D]]
    exact MeasurableSet.iInter fun i ↦
      ((((measurable_pi_apply i).comp (measurable_ginibreShiftedRadialField q)).comp measurable_fst) hB).compl
  have hφ : Measurable φ := (hχ.comp measurable_snd).indicator hD
  have hφI (x : Ω) : φ x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈D
    · rw [show φ x=χ x.2 from indicator_of_mem hx _]
      exact hχI _
    · rw [show φ x=0 from indicator_of_notMem hx _]
      exact ⟨le_rfl,zero_le_one⟩
  have hφOne (x : Ω) (hx : x∉bad) : φ x=1 := by
    have hD' : x∈D := fun i hi ↦ hx (Or.inl ⟨i,hi⟩)
    rw [show φ x=χ x.2 from indicator_of_mem hD' _]
    exact hOne _ (fun hi ↦ hx (Or.inr hi))
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw W k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (W:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hFull := coe_toReal_schurFlagHaarDetMoment_eq_redistributed_canonical d p hW u hMass hPivot z v
  change ((schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) p (6*W)⁻¹ u z v).toReal:ℂ)=
    ∫ X,∫ Y,G (X,Y) ∂ν ∂μ at hFull
  rw [← integral_prod G hG] at hFull
  have hCut : (∫ x,(φ x:ℂ)*G x ∂μ.prod ν)=(∫ x in D,(χ x.2:ℂ)*G x ∂μ.prod ν) := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x∈D <;> simp [φ,hx]
  rw [hFull,← hCut]
  refine (enorm_integral_sub_weighted_on_le (μ.prod ν) hBad φ hφ hφI hφOne hG).trans_eq ?_
  rw [← lintegral_indicator hBad]
  have hm := (measurable_ginibreRingRedistributedIntegrand_pair z A Q V (n:=n)).enorm.indicator hBad
  rw [lintegral_prod_symm' _ hm]
  unfold ginibreRingRedistributedOutsideSiteIntegral
  simp only [μ,ν,W,Nat.cast_add]
  apply lintegral_congr
  intro Y
  apply lintegral_congr
  intro X
  have hEq : (X,Y)∈bad ↔ (∃ i,ginibreShiftedRadialField q X i∈B) ∨
      Y∈ginibreAngularFieldFailure θ := Iff.rfl
  by_cases h : (X,Y)∈bad <;> simp only [hEq] at h <;> simp [bad,ginibreRadialAngularRejected,h,ofReal_norm]

end NHBandPoisson
