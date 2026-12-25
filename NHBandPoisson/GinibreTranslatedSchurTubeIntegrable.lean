module

public import NHBandPoisson.GinibreTranslatedTubeMoment
public import NHBandPoisson.GinibreRetainedRadialSchurIntegrable

/-! The translated radial moment with the smooth angular cutoff has
an integrable Gaussian majorant in the triangular variables. -/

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

theorem ae_norm_ginibreTranslatedWishartTubeMeasure_le (k l n : ℕ) {d : ℝ} (hd : 0≤d) :
    ∀ᵐ X : (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
      ∂ginibreTranslatedWishartTubeMeasure k l n d, ‖X‖≤1+d := by
  unfold ginibreTranslatedWishartTubeMeasure
  filter_upwards [ae_restrict_mem (measurableSet_ginibreScalarWishartTube d)] with X hX
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h₁ : ‖X i-1‖≤d := (Matrix.norm_le_iff hd).mpr fun a b ↦
    (norm_entry_le_ginibreL2OperatorNorm (X i-1) a b).trans (hX i)
  have h₂ := norm_add_le (X i-1) (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
  rw [sub_add_cancel,norm_one] at h₂
  exact h₂.trans ((add_le_add_left h₁ 1).trans_eq (add_comm d 1))

attribute [local irreducible] schurFlagRingSchurCost ginibreSchurMassCost ginibreRingSpecialRadialFactor

set_option maxHeartbeats 2800000 in
theorem integrable_ginibreTranslatedSchur_angular_product_of_moment
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (u : ComplexUnitary R)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ) (hz : ∀ i,‖z i‖≤1)
    (q β : ℝ) (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (χ : U→ℝ) (hχ : Measurable χ) (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (μ : Measure (J→M)) [IsFiniteMeasure μ] {b c : ℝ} (hb : 0≤b) (hc : 0≤c)
    (hMoment : Integrable (fun X : J→M ↦ (1+‖X‖)^(2*ginibreRingSpecialDimension (k+1) l)) μ)
    (hShift : ∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤b)
    (hPref : ∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor ((k+1+n:ℕ):ℝ) n z Y‖≤c) :
    let W := ((k+1+n:ℕ):ℝ)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let Q := ginibreRingCanonicalAmplitude d u
    let V := ginibreRingCanonicalComplement d u
    let A (v : T) := schurFlagUpperOfSpectral z v
    let B := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let α (v : T) := ginibreSchurMassCost B (A v)
    Integrable (fun p : T×U ↦ (Real.exp (-W*(α p.1-q*β)):ℂ)*
      ((χ p.2:ℂ)*(ginibreRingRadialReplacementPrefactor W n z p.2*
        ∫ X : J→M,ginibreRingSpecialRadialFactor z (A p.1) Q V
          (fun i ↦ X i-ginibreRingRadialShift z p.2 i) p.2 ∂μ))) (volume.prod ν) := by
  intro W ν Q V A B α
  let p := 2*ginibreRingSpecialDimension (k+1) l
  let K := ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*(1+b)^p
  let E := ∫ X : J→M,(1+‖X‖)^p ∂μ
  let D := K*E
  let C := Real.exp (W*q*β)*c*D
  have hK : 0≤K := by unfold K ginibreRingSpecialEnvelopeBase; positivity
  have hD : 0≤D := mul_nonneg hK (integral_nonneg fun _ ↦ by positivity)
  have hC : 0≤C := by unfold C; positivity
  let S (v : T) (Y : U) (X : J→M) := ginibreRingSpecialRadialFactor z (A v) Q V
    (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
  let H (v : T) := Real.exp (-(∑ i,‖v i‖^2))
  let θ₀ := 4*(k+1:ℝ)/3
  let G (p : T×U) := (Real.exp (-W*(α p.1-q*β)):ℂ)*
    ((χ p.2:ℂ)*(ginibreRingRadialReplacementPrefactor W n z p.2*∫ X,S p.1 p.2 X ∂μ))
  have hB (i : J) : (ginibreRingFrameBlockRoot d u i).PosDef ∧
      ginibreRingFrameBlockRoot d u i*ginibreRingFrameBlockRoot d u i=
        schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=ginibreRingFrameBlockRoot d u i a b := by
    obtain ⟨h₀,h₁⟩ := ginibreRingFrameBlockRoot_properties d u i (hMass i)
    exact ⟨h₀,h₁,fun _ _ ↦ rfl⟩
  have hCov (i : J) : (schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).PosDef := by
    rw [← ginibreRingAmplitudeActive_gram_eq_blockCovariance d u Q (ginibreRingFrameBlockRoot d u) hB]
    exact ginibreRingAmplitudeActive_gram_posDef hL d u Q (ginibreRingFrameBlockRoot d u) hB i
  have hMassEq (v : T) : α v=schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (A v) :=
    ginibreSchurMassCost_eq_ringSchurCost hL d (schurFlagUnitaryColumns u) (A v)
  have hCost (v : T) : (∑ i,‖v i‖^2)≤α v := by
    rw [hMassEq]
    exact (sum_norm_sq_schurUpper_le_gramTrace z v).trans
      (trace_conjTranspose_mul_le_schurFlagRingSchurCost_of_covariance_posDef d (schurFlagUnitaryColumns u)
        (A v) (schurFlagUnitaryColumns_gram u) hCov)
  have hHM : Measurable H := Real.measurable_exp.comp
    (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const (2:ℕ)).neg
  have hHI : Integrable H := by
    refine ⟨hHM.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hNorm (t : T) : ‖H t‖=H t := Real.norm_of_nonneg (Real.exp_nonneg _)
    simp_rw [hNorm]
    change (∫⁻ t : T,ENNReal.ofReal (Real.exp (-(∑ i,‖t i‖^2))))<⊤
    rw [lintegral_schurUpper_gaussian]
    exact (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
  have hA : Continuous A := continuous_schurFlagUpperOfSpectral.comp
    (continuous_const.prodMk continuous_id)
  have hAM : Measurable A := hA.measurable
  have hα : Measurable α := by
    suffices h : Continuous α from h.measurable
    unfold α ginibreSchurMassCost
    apply continuous_finsetSum
    intro i _
    let C := (frameMassThreePointAverage (finRotate (l+1)) B i)⁻¹
    have hT : Continuous (fun v : T ↦ (A v)ᴴ*B i*(A v)*C) :=
      (((hA.matrix_conjTranspose.matrix_mul (continuous_const (y:=B i))).matrix_mul hA).matrix_mul
        (continuous_const (y:=C)))
    exact Complex.continuous_re.comp hT.matrix_trace
  have hS : Measurable (fun p : T×U ↦
      ginibreRingRadialReplacementPrefactor W n z p.2*∫ X,S p.1 p.2 X ∂μ) :=
    measurable_ginibreRingTranslatedRadialIntegral_measure (n:=n) W μ z (hAM.comp measurable_fst)
      (measurable_const (a:=Q)) (measurable_const (a:=V)) measurable_snd
  have hGM : Measurable G := (Complex.measurable_ofReal.comp
    (Real.measurable_exp.comp (((hα.comp measurable_fst).sub_const (q*β)).const_mul (-W)))).mul
      ((Complex.measurable_ofReal.comp (hχ.comp measurable_snd)).mul hS)
  refine ((hHI.comp_fst ν).const_mul C).mono' hGM.aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  change ‖G x‖≤C*H x.1
  by_cases h0 : χ x.2=0
  · simp only [G,h0,Complex.ofReal_zero,zero_mul,mul_zero,norm_zero]
    exact mul_nonneg hC (Real.exp_nonneg _)
  have hInt : ‖∫ X,S x.1 x.2 X ∂μ‖≤(K*Real.exp (θ₀*α x.1))*E := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [show (K*Real.exp (θ₀*α x.1))*E=∫ X : J→M,(K*Real.exp (θ₀*α x.1))*(1+‖X‖)^p ∂μ
      by exact (integral_const_mul _ _).symm]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hMoment.const_mul _) (.of_forall ?_)
    intro X
    have h := norm_ginibreTranslatedSpecial_le d hL u hMass z (A x.1) hz x.2 hb (hShift _ h0) X
    dsimp only at h
    change ‖S x.1 x.2 X‖≤ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l)*
      (1+b)^p*Real.exp (4*(k+1:ℝ)*((1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (A x.1)))*
      (1+‖X‖)^p at h
    rw [← hMassEq x.1,show 4*(k+1:ℝ)*((1/3)*α x.1)=θ₀*α x.1 by unfold θ₀; ring] at h
    exact h
  have hχ₁ : ‖(χ x.2:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hRange x.2).1]
    exact (hRange x.2).2
  have hBounds : ‖(χ x.2:ℂ)*(ginibreRingRadialReplacementPrefactor W n z x.2*∫ X,S x.1 x.2 X ∂μ)‖≤
      c*((K*Real.exp (θ₀*α x.1))*E) := by
    rw [norm_mul,norm_mul]
    apply (mul_le_of_le_one_left (by positivity) hχ₁).trans
    exact mul_le_mul (hPref _ h0) hInt (norm_nonneg _) hc
  unfold G
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hBounds (Real.exp_nonneg _)).trans ?_
  have hExp : Real.exp (-W*(α x.1-q*β))*Real.exp (θ₀*α x.1)=
      Real.exp (W*q*β)*Real.exp (-(W-θ₀)*α x.1) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = c*K*E*(Real.exp (-W*(α x.1-q*β))*Real.exp (θ₀*α x.1)) := by ring
    _ = C*Real.exp (-(W-θ₀)*α x.1) := by rw [hExp]; unfold C D; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      have hA : 0≤α x.1 := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hCost x.1)
      have hW' : θ₀+1≤W := hW
      nlinarith only [hCost x.1,mul_nonneg (sub_nonneg.mpr hW') hA]

set_option maxHeartbeats 1500000 in
theorem integrable_ginibreTranslatedSchurTube_angular_product
    (d : R≃Site (k+1+n) (l+1)) (hL : 3≤l+1) (u : ComplexUnitary R)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ) (hz : ∀ i,‖z i‖≤1)
    (q β : ℝ) (hW : 4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ))
    (χ : U→ℝ) (hχ : Measurable χ) (hRange : ∀ Y,χ Y∈Icc (0:ℝ) 1)
    (μ : Measure (J→M)) [IsFiniteMeasure μ] {r b c : ℝ} (hr : 0≤r) (hb : 0≤b) (hc : 0≤c)
    (hR : ∀ᵐ X ∂μ,‖X‖≤r)
    (hShift : ∀ Y,χ Y≠0 → ∀ i,‖ginibreRingRadialShift z Y i‖≤b)
    (hPref : ∀ Y,χ Y≠0 → ‖ginibreRingRadialReplacementPrefactor ((k+1+n:ℕ):ℝ) n z Y‖≤c) :
    let W := ((k+1+n:ℕ):ℝ)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let Q := ginibreRingCanonicalAmplitude d u
    let V := ginibreRingCanonicalComplement d u
    let A (v : T) := schurFlagUpperOfSpectral z v
    let B := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
    let α (v : T) := ginibreSchurMassCost B (A v)
    Integrable (fun p : T×U ↦ (Real.exp (-W*(α p.1-q*β)):ℂ)*
      ((χ p.2:ℂ)*(ginibreRingRadialReplacementPrefactor W n z p.2*
        ∫ X : J→M,ginibreRingSpecialRadialFactor z (A p.1) Q V
          (fun i ↦ X i-ginibreRingRadialShift z p.2 i) p.2 ∂μ))) (volume.prod ν) := by
  apply integrable_ginibreTranslatedSchur_angular_product_of_moment d hL u hMass z hz q β hW
    χ hχ hRange μ hb hc _ hShift hPref
  let p := 2*ginibreRingSpecialDimension (k+1) l
  have hM : Measurable (fun X : J→M ↦ (1+‖X‖)^p) := by
    change Measurable (fun X : J→F→F→ℂ ↦ (1+‖X‖)^p)
    exact ((continuous_const.add continuous_norm).pow p).measurable
  refine (integrable_const ((1+r)^p)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [hR] with X hX
  change ‖(1+‖X‖)^p‖≤(1+r)^p
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right hX 1) p

end NHBandPoisson
