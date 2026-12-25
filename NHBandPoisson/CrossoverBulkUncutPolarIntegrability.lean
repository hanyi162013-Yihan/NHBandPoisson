module

public import NHBandPoisson.CrossoverBulkFullHaarCoarea
public import NHBandPoisson.GinibreWishartFieldMoments
public import NHBandPoisson.GinibreMicroscopicHaarTranslated

/-! Polynomial integrability of the uncut polar Schur moment at every
fixed width. This step requires no upper bound on the aspect ratio. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal NNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "R" => F⊕Fin m
local notation "U" => J→ComplexUnitary F
local notation "Ω" => (J→M)×U

set_option maxHeartbeats 4600000 in
theorem integrable_ginibreRingRedistributedIntegrand_canonical_uncut
    (hL : 3≤l+1) (d : R≃Site (k+1+n) (l+1)) (u : ComplexUnitary R)
    (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ) (A : M) (hz : ∀ a,‖z a‖≤1) :
    let W : ℝ := ((k+1+n:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+1) (k+1))
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z A
      (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
        (μ.prod ν) := by
  intro W μ ν
  let Q := ginibreRingCanonicalAmplitude d u
  let V := ginibreRingCanonicalComplement d u
  let B := ginibreRingFrameBlockRoot d u
  let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q V x.1 x.2 n
  let p := 2*ginibreRingSpecialDimension (k+1) l
  let s := ((k+1)*n)*(l+1)
  let C₀ := ginibreRingSpecialEnvelopeBase (k+1)^(ginibreRingSpecialDimension (k+1) l) *
    Real.exp (4*(k+1:ℝ)*((1/3)*schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A))
  let C₁ := ((k+1).factorial:ℝ)^(n*(l+1))
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hQ (i : J) : (B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=B i a b :=
    ⟨(ginibreRingFrameBlockRoot_properties d u i (hMass i)).1,
      (ginibreRingFrameBlockRoot_properties d u i (hMass i)).2,fun _ _ ↦ rfl⟩
  have hSpec (x : Ω) := norm_det_ginibreRingSpecial_polynomial_le hL (Nat.succ_pos k)
    d u Q V B (ginibreRingCanonicalComplement_isometry d u) hQ z A x.1 x.2 hz
  let w : ℝ≥0 := ((k+1+n:ℕ):ℝ≥0)
  have hw : 0<w := Nat.cast_pos.mpr (by omega)
  have hI : Integrable (fun x : J→M ↦ (1+‖x‖)^(p+s)) μ := by
    have h : Integrable (fun x : J→M ↦ (1+‖x‖)^(p+s))
        (Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) :=
      integrable_ginibreScaledWishartField_one_add_norm_pow w hw (k+1) (Nat.succ_pos k) le_rfl (p+s)
    simpa only [μ,W,w,NNReal.coe_natCast] using h
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hInt : Integrable (fun x : Ω ↦ C₀*C₁*(1+‖x.1‖)^(p+s)) (μ.prod ν) :=
    ((hI.comp_fst (ν:=ν)).const_mul _)
  have hG : Measurable G := measurable_ginibreRingRedistributedIntegrand_pair z A Q V
  refine hInt.mono' hG.aestronglyMeasurable ?_
  have hPos : ∀ᵐ X : J→M ∂μ,∀ i,(X i).PosDef := by
    rw [ae_all_iff]
    intro i
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1)) := by
      unfold ginibreScaledWishartLaw
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_const_smul (W:ℝ)⁻¹).aemeasurable).mpr inferInstance
    exact (measurePreserving_eval (μ:=fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1)) i).quasiMeasurePreserving.ae
      (by simpa only [w,W,NNReal.coe_natCast] using ae_ginibreScaledWishartLaw_posDef_of_le (k:=k+1) w hw le_rfl)
  filter_upwards [(measurePreserving_fst (μ:=μ) (ν:=ν)).quasiMeasurePreserving.ae hPos] with x hX
  have hOrd (i : J) :
      ‖ginibreRingOrdinaryRedistributedFactor z x.1 x.2 i‖^n ≤
        ((k+1).factorial:ℝ)^n*(1+‖x.1‖)^((k+1)*n) := by
    have h := norm_det_ginibreRingOrdinary_redistributed_le hL z x.1 x.2 i (hX i).posSemidef
      (e:=1) zero_le_one hz
    have h₀ := (ginibreRingAngularGap_range x.2 i).1
    have hExp : Real.exp (-ginibreRingAngularGap x.2 i/18)≤1 := by
      apply Real.exp_le_one_iff.mpr
      linarith only [h₀]
    have h₁ : ‖ginibreRingOrdinaryRedistributedFactor z x.1 x.2 i‖≤‖(x.1 i+(1:M)).det‖ := by
      apply (h.trans ?_).trans (Complex.re_le_norm _)
      simpa only [one_pow,Complex.ofReal_one,one_smul] using sub_le_self ((x.1 i+(1:M)).det.re)
        (mul_nonneg (sub_nonneg.mpr hExp) (Complex.nonneg_iff.mp (hX i).posSemidef.det_nonneg).1)
    have h₂ : ‖(x.1 i+(1:M)).det‖≤((k+1).factorial:ℝ)*(1+‖x.1‖)^(k+1) := by
      have hN : ‖x.1 i+(1:M)‖≤1+‖x.1‖ := (norm_add_le _ _).trans (by
        rw [norm_one,add_comm 1]
        exact add_le_add_left (norm_le_pi_norm x.1 i) 1)
      simpa only [Fintype.card_fin,Fintype.card_perm] using norm_det_le_of_entries_le (x.1 i+(1:M))
        (fun a b ↦ (Matrix.norm_entry_le_entrywise_sup_norm _ (i:=a) (j:=b)).trans hN)
    simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) n
  have hProduct : (∏ i,‖ginibreRingOrdinaryRedistributedFactor z x.1 x.2 i‖^n)≤
      C₁*(1+‖x.1‖)^s := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hOrd i)).trans_eq ?_
    simp only [C₁,s,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul]
  change ‖G x‖≤_
  unfold G ginibreRingRedistributedIntegrand ginibreFormalFactoredDeterminant
  simp only [norm_mul,norm_prod,norm_pow]
  have hg : 0≤C₀*(1+‖x.1‖)^p := by unfold C₀ ginibreRingSpecialEnvelopeBase; positivity
  have hS : ‖ginibreRingSpecialRadialFactor z A Q V x.1 x.2‖ ≤ C₀*(1+‖x.1‖)^p := by
    simpa only [ginibreRingSpecialRadialFactor,C₀,p,Nat.cast_succ,mul_assoc,mul_left_comm,mul_comm] using hSpec x
  refine (mul_le_mul hS hProduct (by positivity) hg).trans_eq ?_
  change (C₀*(1+‖x.1‖)^p)*(C₁*(1+‖x.1‖)^s)=_
  rw [pow_add]
  ring

local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "T" => FlagLowerEntry (k+1)→ℂ

set_option maxHeartbeats 2700000 in
theorem coe_toReal_schurFlagFiniteDividedDensity_eq_fullTangentCoarea_of_width
    (d : R≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (hN : k+1+m=(k+1+n)*(l+1)) (hL : 3≤l+1) {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ)
    (hWide : 6*(Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1)≤k+1+n)
    (z : F→ℂ) (hz : ∀ i,‖z i‖≤1)
    (hν₀ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠0)
    (hν₁ : ginibreFrameTrueTangentMeasure k l (k+1+n) q univ≠⊤)
    :
    let W := k+1+n
    let N := W*(l+1)
    let K := (complexWishartDensityConstant (k+1) n)^(l+1)*
      (complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
    let P := ginibrePositiveFramePartition (k:=k+1) (n:=l) W q
    let ν := ginibreFrameNormalizedTrueTangentMeasure k l W q
    let c : ℝ := schurFlagReferenceVolumeFactor N (k+1)*(((W:ℝ)/Real.pi)^((k+1)*N)*K.toReal)*
      Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ))*P.toReal
    ((schurFlagFiniteDividedDensity d p z).toReal:ℂ) = (c:ℂ)*
      ∫ x : X,ginibreSchurMassShiftedTriangularIntegral W q z
        (fun p : (J→M)×T ↦ ginibreSchurGramSoftRetainedMoment z 0 ∅ n (fun _ ↦ 1) p.1 p.2)
        (ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))) ∂ν := by
  intro W N K P ν c
  have hW : 0<W := by unfold W; omega
  let w := Module.finrank ℝ (HermitianMatrixCoordinates (k+1))+(k+1)+1
  have hH := lintegral_schurFlagHaarCovarianceReciprocal_ne_top d hL hWide
    (show k+1≤2*w by unfold w; omega)
    (show Module.finrank ℝ (HermitianMatrixCoordinates (k+1))<w+(k+1) by unfold w; omega)
  have hFin := schurFlagFiniteDividedDensity_ne_top_of_HaarMoment d p hW hH z
  have hInt : ∀ᵐ u : ComplexUnitary R ∂complexUnitaryHaar R,∀ v : T,
      Integrable (fun x : Ω ↦ ginibreRingRedistributedIntegrand z (schurFlagUpperOfSpectral z v)
        (ginibreRingCanonicalAmplitude d u) (ginibreRingCanonicalComplement d u) x.1 x.2 n)
        ((Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) (k+1) (k+1))).prod
          (Measure.pi (fun _ : J ↦ complexUnitaryHaar F))) := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n)] with u hu
    exact fun v ↦ integrable_ginibreRingRedistributedIntegrand_canonical_uncut hL d u hu z
      (schurFlagUpperOfSpectral z v) hz
  exact coe_toReal_schurFlagFiniteDividedDensity_eq_fullTangentCoarea d p hN hL hq hδ hδ' hBulk
    z hFin hν₀ hν₁ hInt

end NHBandPoisson
