module

public import NHBandPoisson.GinibreTranslatedSchurTubeIntegrable
public import NHBandPoisson.GinibreRetainedRadialSchurAssembly

/-! At a fixed positive frame, the original translated moment can
be reordered into the retained dense-unit orbital integrand. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => (J→ComplexUnitary F)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

attribute [local irreducible] ginibreSchurMassCost ginibreRingSpecialRadialFactor

set_option maxHeartbeats 9900000 in
theorem ginibreTranslatedSchurAssembly_of_moment
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (x : X) (a : ℂ) (u : F→ℂ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (χ : U→ℝ) (hχ : Measurable χ) (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (μ : Measure (J→M)) [IsFiniteMeasure μ] {b c : ℝ} (hb : 0≤b) (hc : 0≤c)
    (hMoment : Integrable (fun r : J→M ↦ (1+‖r‖)^(2*ginibreRingSpecialDimension (k+1) l)) μ) :
    let W := ((k+1+n:ℕ):ℝ)
    let N := W*(l+1:ℝ)
    let z (i : F) := a+((Real.sqrt N)⁻¹:ℝ)*u i
    let q := ‖a‖^2
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let g (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure μ z n χ p.1 p.2
    let c₀ := (N/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let m₀ : ℂ := (ginibreWishartTiltMass W (k+1) n).toReal
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F×F))
    (∀ i,‖z i‖≤1) → Δ≠0 →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤b) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor W n z Y‖≤c) →
    (c₀:ℂ)*(Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*
        ginibreSchurMassShiftedTriangularIntegral (k+1+n) q z g B =
      Δ*m₀^(l+1)*(∫ Y,(∫ r,(χ Y:ℂ)*ginibreRingOrdinaryAngularFactor W n q Y*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
        ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂μ) ∂ν) := by
  intro W N z q ν B g c₀ m₀ Δ hz hΔ hShift hPref
  let A (v : T) := schurFlagUpperOfSpectral z v
  let Q := ginibreGramBlockAmplitude B
  let V := ginibreGramBlockComplement B
  let β := ginibreSchurMassCost B (1:M)
  let w (v : T) := Real.exp (-W*(ginibreSchurMassCost B (A v)-q*β))
  let S (v : T) (Y : U) (r : J→M) := ginibreRingSpecialRadialFactor z (A v) Q V
    (fun i ↦ r i-ginibreRingRadialShift z Y i) Y
  let P (Y : U) := ginibreRingRadialReplacementPrefactor W n z Y
  let K (v : T) (Y : U) := P Y*∫ r,S v Y r ∂μ
  let D (v : T×U) := (w v.1:ℂ)*((χ v.2:ℂ)*K v.1 v.2)
  let E : ℂ := Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ))
  let B₀ := anchoredConeField (ginibreFrameClosedAnchoredReadout x)
  have hB₀ (i : J) : (B₀ i).PosDef := by
    rw [show B₀ i=_ from ginibreFrameClosedAnchoredReadout_gram x i]
    apply Matrix.PosDef.mul_conjTranspose_self
    exact Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit
  obtain ⟨hB,hSum⟩ := ginibreNormalizeSchurMassField_positive B₀ hB₀
  obtain ⟨v,hv,_⟩ := exists_ginibreGramBlockAmplitude_squareRoots d B hB hSum
  have hMass (i : J) : (schurFlagRingBlockMass d (schurFlagUnitaryColumns v) i).PosDef := by
    rw [hv]
    exact hB i
  have hQ : ginibreRingCanonicalAmplitude d v=Q := by
    unfold ginibreRingCanonicalAmplitude ginibreRingFrameBlockRoot Q ginibreGramBlockAmplitude
    rw [hv]
  have hV : ginibreRingCanonicalComplement d v=V := by
    unfold ginibreRingCanonicalComplement V ginibreGramBlockComplement
    rw [hQ]
  have hD : Integrable D (volume.prod ν) := by
    have h := integrable_ginibreTranslatedSchur_angular_product_of_moment d hL v hMass z hz q β hW
      χ hχ hRange μ hb hc hMoment hShift hPref
    dsimp only at h
    simp_rw [hQ,hV,hv] at h
    exact h
  have hSwap : ginibreSchurMassShiftedTriangularIntegral (k+1+n) q z g B =
      ∫ Y,(χ Y:ℂ)*(∫ t : T,(w t:ℂ)*K t Y) ∂ν := by
    calc
      _ = ∫ t : T,∫ Y,D (t,Y) ∂ν := by
        unfold ginibreSchurMassShiftedTriangularIntegral
        apply integral_congr_ae
        apply ae_of_all
        intro t
        change (w t:ℝ) • (∫ Y,(χ Y:ℂ)*K t Y ∂ν)=∫ Y,D (t,Y) ∂ν
        rw [Complex.real_smul,← integral_const_mul]
      _ = ∫ Y,(∫ t : T,D (t,Y)) ∂ν := (integral_prod D hD).symm.trans (integral_prod_symm D hD)
      _ = _ := by
        apply integral_congr_ae
        apply ae_of_all
        intro Y
        change (∫ t : T,D (t,Y))=(χ Y:ℂ)*(∫ t : T,(w t:ℂ)*K t Y)
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply ae_of_all
        intro t
        unfold D
        ring
  rw [hSwap]
  change ((c₀:ℂ)*E)*(∫ Y,(χ Y:ℂ)*(∫ t : T,(w t:ℂ)*K t Y) ∂ν)=_
  rw [← integral_const_mul ((c₀:ℂ)*E),← integral_const_mul (Δ*m₀^(l+1))]
  apply integral_congr_ae
  apply ae_of_all
  intro Y
  by_cases h0 : χ Y=0
  · simp only [h0,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]
  have hW₀ : 0<W := by unfold W; positivity
  have hInt := integrable_ginibreRetainedRadialSchur_product_of_moment hL d x a z hz hW Y μ hMoment
  have h := ginibreRetainedRadialSchurAssembly hL x a u hW₀ n Y μ hInt hΔ
  dsimp only at h
  rw [mul_comm (l+1:ℝ) W] at h
  change (c₀:ℂ)*(E*(∫ t : T,(w t:ℂ)*K t Y))=
    Δ*(m₀^(l+1)*ginibreRingOrdinaryAngularFactor W n q Y*
      Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
      ∫ r,ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂μ) at h
  calc
    _ = (χ Y:ℂ)*((c₀:ℂ)*(E*(∫ t : T,(w t:ℂ)*K t Y))) := by ring
    _ = _ := by rw [h]; simp only [integral_const_mul]; ring

set_option maxHeartbeats 1500000 in
theorem ginibreTranslatedSchurTubeAssembly
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (x : X) (a : ℂ) (u : F→ℂ)
    (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (χ : U→ℝ) (hχ : Measurable χ) (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (μ : Measure (J→M)) [IsFiniteMeasure μ] {r b c : ℝ} (hr : 0≤r) (hb : 0≤b) (hc : 0≤c)
    (hR : ∀ᵐ Rᵣ ∂μ,‖Rᵣ‖≤r) :
    let W := ((k+1+n:ℕ):ℝ)
    let N := W*(l+1:ℝ)
    let z (i : F) := a+((Real.sqrt N)⁻¹:ℝ)*u i
    let q := ‖a‖^2
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let g (p : (J→M)×T) := ginibreSchurGramTranslatedMomentOfMeasure μ z n χ p.1 p.2
    let c₀ := (N/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let m₀ : ℂ := (ginibreWishartTiltMass W (k+1) n).toReal
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F×F))
    (∀ i,‖z i‖≤1) → Δ≠0 →
    (∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤b) →
    (∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor W n z Y‖≤c) →
    (c₀:ℂ)*(Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*
        ginibreSchurMassShiftedTriangularIntegral (k+1+n) q z g B =
      Δ*m₀^(l+1)*(∫ Y,(∫ r,(χ Y:ℂ)*ginibreRingOrdinaryAngularFactor W n q Y*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
        ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂μ) ∂ν) := by
  apply ginibreTranslatedSchurAssembly_of_moment d hL x a u hW χ hχ hRange μ hb hc
  let p := 2*ginibreRingSpecialDimension (k+1) l
  have hM : Measurable (fun x : J→M ↦ (1+‖x‖)^p) := by
    change Measurable (fun x : J→F→F→ℂ ↦ (1+‖x‖)^p)
    exact ((continuous_const.add continuous_norm).pow p).measurable
  refine (integrable_const ((1+r)^p)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [hR] with y hy
  change ‖(1+‖y‖)^p‖≤(1+r)^p
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right hy 1) p

end NHBandPoisson
