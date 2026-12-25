module

public import NHBandPoisson.GinibreScalarReferenceMarginals
public import NHBandPoisson.GinibreFramePhysicalJacobianMoments
public import NHBandPoisson.GinibreWishartCenteredTracePowers
public import NHBandPoisson.GinibreWishartQuadraticMoments


/-! Direct Jacobian, frame-height, and radial trace moments on the weighted
scalar reference law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3300000 in
theorem exists_ginibreWeightedScalarReference_frame_moments
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k m : ℕ) :
    ∃ W₀ : ℕ, ∃ ε₀ η : ℝ, ∃ C₁ C₂ : ℝ≥0∞, 0<ε₀ ∧ 0<η ∧ C₁≠⊤ ∧ C₂≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
        let X := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
        let μ := (ginibreFrameNormalizedTrueTangentMeasure k n W q).restrict (ginibreFrameClippingBox ε)
        ∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
          (ν : Measure Y) (ω : Measure Z) [SFinite ν] [SFinite ω],
          ν Set.univ≤1 → ω Set.univ≤1 →
        ∀ w : Z → ℝ≥0∞, Measurable w → ∀ {B : ℝ≥0∞}, B≠⊤ → (∫⁻ z, (w z)^2 ∂ω)≤B →
        let η := μ.prod (ν.prod (ω.withDensity w))
        let s := Real.sqrt ((n+1:ℝ)/W)
        (∫⁻ x : X×Y×Z, ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x.1)^(k+1)-1‖^m) ∂η)≤
          B^(1/2:ℝ)*C₁*ENNReal.ofReal (s^m) ∧
        (∫⁻ x : X×Y×Z, ENNReal.ofReal ((ginibreFrameActualPrefixDeviation x.1)^m) ∂η)≤
          B^(1/2:ℝ)*C₂*ENNReal.ofReal (s^m) := by
  obtain ⟨W₁,ε₁,t₁,C₁,hε₁,ht₁,hC₁,hJ⟩ := exists_ginibreFrameRetained_tensorJacobian_moment hδ hδ' k m
  obtain ⟨W₂,ε₂,t₂,C₂,hε₂,ht₂,hC₂,hH⟩ := exists_ginibreFrameRetained_prefixDeviation_moment hδ hδ' k m
  refine ⟨max W₁ W₂,min ε₁ ε₂,min t₁ t₂,C₁,C₂,lt_min hε₁ hε₂,lt_min ht₁ ht₂,hC₁,hC₂,?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε hCut hh X μ Y Z _ _ ν ω _ _ hν hω w hw B hB hw₂ η s
  let f (x : X) := ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)-1‖^m)
  let g (x : X) := ENNReal.ofReal ((ginibreFrameActualPrefixDeviation x)^m)
  have hf : Measurable f := (((measurable_ginibreFramePhysicalJacobian.pow_const _).sub_const 1).norm.pow_const _).ennreal_ofReal
  have hg : Measurable g := (measurable_ginibreFrameActualPrefixDeviation.pow_const _).ennreal_ofReal
  have hF : (∫⁻ x, f x ∂μ)≤C₁*ENNReal.ofReal (s^m) := by
    simpa only [f,ginibreFrameTensorPhysicalPrefix_inverseMean_det] using
      hJ hL ((le_max_left _ _).trans hW₀) hW hq hBulk hε (hCut.trans (min_le_left _ _)) (hh.trans (min_le_left _ _))
  have hG : (∫⁻ x, g x ∂μ)≤C₂*ENNReal.ofReal (s^m) :=
    hH hL ((le_max_right _ _).trans hW₀) hW hq hBulk hε (hCut.trans (min_le_right _ _)) (hh.trans (min_le_right _ _))
  exact ⟨(lintegral_fst_ginibreScalarReference_le μ ν ω hν hω w hw hB hw₂ f hf).trans
    ((mul_le_mul' le_rfl hF).trans_eq (mul_assoc _ _ _).symm),
    (lintegral_fst_ginibreScalarReference_le μ ν ω hν hω w hw hB hw₂ g hg).trans
      ((mul_le_mul' le_rfl hG).trans_eq (mul_assoc _ _ _).symm)⟩

set_option maxHeartbeats 2500000 in
theorem lintegral_ginibreWeightedScalarReference_radial_trace_moments
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ω : Measure Z) [SFinite ω] (hμ : μ Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    {k l W : ℕ} (hk : 0<k) (hW : 4≤W) (p : ℕ) {a : ℝ} (ha : 0≤a) (ha' : a≤(W:ℝ)/2) :
    let Y := Fin (l+1) → Matrix (Fin k) (Fin k) ℂ
    let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W k)
    let η := μ.prod (ν.prod (ω.withDensity w))
    let s := Real.sqrt ((l+1:ℝ)/W)
    (∫⁻ x : X×Y×Z, ENNReal.ofReal (|ginibreWishartFieldCenteredTrace x.2.1|^p) ∂η)≤
        B^(1/2:ℝ)*(2*ENNReal.ofReal ((p.factorial:ℝ)*Real.exp (2*(k:ℝ))))*ENNReal.ofReal (s^p) ∧
    (∫⁻ x : X×Y×Z, ENNReal.ofReal (Real.exp (a*|ginibreWishartFieldCenteredTrace x.2.1|)) ∂η)≤
        B^(1/2:ℝ)*2*ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2*((l+1:ℝ)/W))) := by
  intro Y ν η s
  let _ (i : Fin (l+1)) : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W k) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self k W
  let f (y : Y) := ENNReal.ofReal (|ginibreWishartFieldCenteredTrace y|^p)
  let g (y : Y) := ENNReal.ofReal (Real.exp (a*|ginibreWishartFieldCenteredTrace y|))
  have hT : Measurable (fun y : Y ↦ |ginibreWishartFieldCenteredTrace y|) :=
    continuous_abs.measurable.comp measurable_ginibreWishartFieldCenteredTrace
  have hf : Measurable f := (hT.pow_const _).ennreal_ofReal
  have hg : Measurable g := (Real.measurable_exp.comp (hT.const_mul _)).ennreal_ofReal
  have hF : (∫⁻ y, f y ∂ν)≤(2*ENNReal.ofReal ((p.factorial:ℝ)*Real.exp (2*(k:ℝ))))*ENNReal.ofReal (s^p) := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      (lintegral_pow_abs_ginibreWishartFieldCenteredTrace_le (J:=Fin (l+1)) hk hW p)
  have hG : (∫⁻ y, g y ∂ν)≤2*ENNReal.ofReal (Real.exp (2*(k:ℝ)*a^2*((l+1:ℝ)/W))) := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      (lintegral_exp_abs_ginibreWishartFieldCenteredTrace_le (J:=Fin (l+1)) hk (by omega) ha ha')
  exact ⟨(lintegral_mid_ginibreScalarReference_le μ ν ω hμ hω w hw hB hw₂ f hf).trans
    ((mul_le_mul' le_rfl hF).trans_eq (mul_assoc _ _ _).symm),
    (lintegral_mid_ginibreScalarReference_le μ ν ω hμ hω w hw hB hw₂ g hg).trans
      ((mul_le_mul' le_rfl hG).trans_eq (mul_assoc _ _ _).symm)⟩

end NHBandPoisson
