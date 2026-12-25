module

public import NHBandPoisson.GinibreWishartFieldTail
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! The translated special determinant can be restricted to the bounded
radial tube with a weighted Wishart tail error. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "L" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => ComplexUnitary F

attribute [local irreducible] ginibreRingSpecialRadialFactor schurFlagRingSchurCost

set_option maxHeartbeats 4200000 in
theorem norm_ginibreTranslatedSpecial_le
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (u : ComplexUnitary R)
    (hB : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ) (A : M) (hz : ∀ j,‖z j‖≤1) (Y : L→U) {b : ℝ} (hb : 0≤b)
    (hShift : ∀ i,‖ginibreRingRadialShift z Y i‖≤b) (X : L→M) :
    let p := 2*ginibreRingSpecialDimension (k+1) l
    let S (X : L→M) := ginibreRingSpecialRadialFactor z A (ginibreRingCanonicalAmplitude d u)
      (ginibreRingCanonicalComplement d u) (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    let C := ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
      (1+b)^p*Real.exp (4*(k+1:ℝ)*((1/3)*α))
    ‖S X‖≤C*(1+‖X‖)^p := by
  intro p S α C
  let D (i : L) := ginibreRingRadialShift z Y i
  let Q := ginibreRingCanonicalAmplitude d u
  let V := ginibreRingCanonicalComplement d u
  let A₀ := ginibreRingFrameBlockRoot d u
  have hV : Vᴴ*V=1 := ginibreRingCanonicalComplement_isometry d u
  have hA (i : L) : (A₀ i).PosDef ∧
      A₀ i*A₀ i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧ ∀ a b,Q (i,a) b=A₀ i a b := by
    obtain ⟨h₀,h₁⟩ := ginibreRingFrameBlockRoot_properties d u i (hB i)
    exact ⟨h₀,h₁,fun _ _ ↦ rfl⟩
  have h₁ := norm_det_ginibreRingSpecial_polynomial_le hL (Nat.succ_pos k) d u Q V A₀ hV hA z A (X-D) Y hz
  dsimp only at h₁
  have h₁' : ‖S X‖≤ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
      (1+‖X-D‖)^p*Real.exp (4*(k+1:ℝ)*((1/3)*α)) := by
    simpa only [S,ginibreRingSpecialRadialFactor,Pi.sub_apply,D,Nat.cast_succ] using h₁
  have hd : ‖D‖≤b := (pi_norm_le_iff_of_nonneg hb).mpr hShift
  have h₂ : 1+‖X-D‖≤(1+‖X‖)*(1+b) := by
    have h := (norm_sub_le X D).trans (add_le_add le_rfl hd)
    nlinarith only [h,mul_nonneg (norm_nonneg X) hb]
  unfold C
  rw [show ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
        (1+b)^p*Real.exp (4*(k+1:ℝ)*((1/3)*α))*(1+‖X‖)^p=
      ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
        ((1+‖X‖)*(1+b))^p*Real.exp (4*(k+1:ℝ)*((1/3)*α)) by rw [mul_pow]; ring]
  exact h₁'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ p) (by unfold ginibreRingSpecialEnvelopeBase; positivity))
    (by positivity))

set_option maxHeartbeats 4200000 in
theorem integrable_and_enorm_ginibreTranslatedSpecial_sub_tube_le
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (u : ComplexUnitary R)
    (hB : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ) (A : M) (hz : ∀ j,‖z j‖≤1) (Y : L→U) {b : ℝ} (hb : 0≤b)
    (hShift : ∀ i,‖ginibreRingRadialShift z Y i‖≤b)
    (r : ℝ) :
    let W := k+1+n
    let p := 2*ginibreRingSpecialDimension (k+1) l
    let μ := Measure.pi (fun _ : L ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let B := ginibreScalarWishartTube (k:=k) (l:=l) r
    let S (X : L→M) := ginibreRingSpecialRadialFactor z A (ginibreRingCanonicalAmplitude d u)
      (ginibreRingCanonicalComplement d u) (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    let C := ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
      (1+b)^p*Real.exp (4*(k+1:ℝ)*((1/3)*α))
    2*p≤W →
    Integrable S μ ∧
      ‖(∫ X,S X ∂μ)-(∫ X in B,S X ∂μ)‖ₑ≤
      ENNReal.ofReal C*(∫⁻ X : L→M in Bᶜ,ENNReal.ofReal ((1+‖X‖)^p) ∂μ) := by
  intro W p μ B S α C hDegree
  let D (i : L) := ginibreRingRadialShift z Y i
  let Q := ginibreRingCanonicalAmplitude d u
  let V := ginibreRingCanonicalComplement d u
  have hC : 0≤C := by unfold C ginibreRingSpecialEnvelopeBase; positivity
  have hEnvelope (X : L→M) : ‖S X‖≤C*(1+‖X‖)^p :=
    norm_ginibreTranslatedSpecial_le d hL u hB z A hz Y hb hShift X
  have hS : Measurable S := by
    have hX : Measurable (fun X : L→M ↦ X-D) := measurable_pi_iff.mpr fun i ↦ by
      change Measurable (fun X : L→M ↦ X i-D i)
      exact (measurable_pi_apply i).sub_const _
    have h := measurable_ginibreRingRedistributedIntegrand_of_measurable z (measurable_const (a:=A))
      (measurable_const (a:=Q)) (measurable_const (a:=V)) hX (measurable_const (a:=Y)) 0
    simpa only [S,ginibreRingRedistributedIntegrand,ginibreFormalFactoredDeterminant,pow_zero,
      Finset.prod_const_one,mul_one,ginibreRingSpecialRadialFactor,Pi.sub_apply,D,Q,V] using h
  have hPoint (X : L→M) : ‖S X‖ₑ≤ENNReal.ofReal C*ENNReal.ofReal ((1+‖X‖)^p) := by
    rw [← ENNReal.ofReal_mul hC,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hEnvelope X)
  have hI : Integrable S μ := by
    refine ⟨hS.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine (lintegral_mono hPoint).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h := lintegral_ginibreWishart_field_one_add_norm_pow_le (J:=L) W (Nat.succ_pos k)
      (Nat.le_add_right _ _) p hDegree
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top))
  refine ⟨hI,?_⟩
  have hSet : MeasurableSet B := measurableSet_ginibreScalarWishartTube r
  rw [← integral_add_compl hSet hI,add_sub_cancel_left]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hPoint).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end NHBandPoisson
