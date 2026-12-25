module

public import NHBandPoisson.CrossoverSpatialMicroscopicMarkedCoarea
public import NHBandPoisson.CrossoverSpatialMicroscopicHaarTestTransport
public import NHBandPoisson.CrossoverSpatialCalibratedResponseLimit

/-! The finite microscopic marked coarea formula with the normalized
true-frame and radial-angular determinant response. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem crossoverSpatialCenteredHaarPinNormalization_ne_top (k l p : ℕ)
    (hMass : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤) :
    crossoverSpatialCenteredHaarPinNormalization k l p ≠ ⊤ := by
  let W := (k+1)+p
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr (by unfold W; omega)
  obtain ⟨_,hZ,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=l) (q:=0) (δ:=1)
    le_rfl zero_lt_one le_rfl (by norm_num) hW
  have hc (n : ℕ) : complexWishartDensityConstant (k+1) n ≠ ⊤ := complexWishartDensityConstant_ne_top _ _
  have hc₀ (n : ℕ) : complexWishartDensityConstant (k+1) n ≠ 0 := complexWishartDensityConstant_ne_zero _ _
  unfold crossoverSpatialCenteredHaarPinNormalization
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hc p)) (ENNReal.inv_ne_top.mpr (hc₀ _))) hZ) hMass)

set_option maxHeartbeats 9000000 in
theorem ofReal_crossoverSpatialCenteredDividedPrefactor (k l p : ℕ) (hp : 0 < p)
    (hMass : ginibreFrameTrueTangentMeasure k l ((k+1)+p) 0 univ ≠ ⊤) :
    let W := (k+1)+p
    let N := W*(l+1)
    let K := ENNReal.ofReal (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
    ENNReal.ofReal (crossoverSpatialCenteredDividedPrefactor k l p) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1)) * K⁻¹ *
        ((crossoverSpatialPolarResponseRatio k l W)⁻¹ * crossoverSpatialCenteredHaarPinNormalization k l p) := by
  intro W N K
  let R := ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1))
  let H := crossoverSpatialCenteredHaarPinNormalization k l p
  let T := crossoverSpatialPolarResponseRatio k l W
  let F := (ginibreTangentFourierDeterminant l 0)^((k+1)*(k+1))
  have hF : 0 < F := pow_pos (ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l) _
  have hW : 0 < W := by unfold W; omega
  have hWp : k+1 < W := by unfold W; omega
  have hN : 0 < N := Nat.mul_pos hW (Nat.succ_pos _)
  have hK : K ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hKreal : K.toReal = ((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)) :=
    ENNReal.toReal_ofReal (by positivity)
  obtain ⟨hT,_⟩ := crossoverSpatialPolarResponseRatio_ne_zero_ne_top k l W hWp
  have hH : H ≠ ⊤ := crossoverSpatialCenteredHaarPinNormalization_ne_top k l p hMass
  have hFin : R*K⁻¹*(T⁻¹*H) ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hK))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hT) hH)
  have hRef : 0 ≤ schurFlagReferenceVolumeFactor N (k+1) := by unfold schurFlagReferenceVolumeFactor; positivity
  change _ = R*K⁻¹*(T⁻¹*H)
  rw [← ENNReal.ofReal_toReal hFin]
  congr 1
  have hTR : T.toReal = (crossoverSpatialRadialPolarNormalization k l W).toReal/F := by
    unfold T crossoverSpatialPolarResponseRatio
    exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hF.le)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,hKreal,hTR]
  unfold R crossoverSpatialCenteredDividedPrefactor
  rw [ENNReal.toReal_ofReal hRef]
  change schurFlagReferenceVolumeFactor N (k+1)*H.toReal*F/
    ((crossoverSpatialRadialPolarNormalization k l W).toReal*
      (((N:ℝ)/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))) = _
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv] <;> ring

variable {k l m p : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "R" => F ⊕ Fin m
local notation "M" => Matrix F F ℂ
local notation "P" => FlagLowerEntry (k+1) → ℂ
local notation "Z" => F → ℂ
local notation "W" => ((k+1)+p)
local notation "Profile" => F → J → ℝ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 16000000 in
theorem lintegral_ringShiftedOrderedRightProfiles_eq_normalizedSpatialResponse
    {N : ℕ} (hSize : (l+1)*W = N+1) (hRank : (k+1)+m = N+1)
    (hp : 0 < p) (hL : 3 ≤ l+1)
    (hMass₀ : ginibreFrameTrueTangentMeasure k l W 0 univ ≠ 0)
    (hMassF : ginibreFrameTrueTangentMeasure k l W 0 univ ≠ ⊤)
    (a : J → ℂ) (g : Z × Profile → ℝ≥0∞) (hg : Measurable g)
    (E : Set Z) (hSupp : ∀ ξ ∉ E, ∀ v, g (ξ,v) = 0)
    (hInt : ∀ ξ ∈ E, Integrable (crossoverSpatialPinCoordinateWeight k l W ξ a)
      (crossoverSpatialPinProductMeasure k l W)) :
    let n := (l+1:ℝ)*((W:ℕ):ℝ)
    let c := crossoverSpatialMicroscopicScale l W
    let δ (i : J) := c*a i
    let B (X₀ : BandMatrix W (l+1)) := X₀ + Matrix.diagonal (fun i : Site W (l+1) ↦ δ i.1)
    let S := ENNReal.ofReal (n⁻¹^((k+1)+ginibreTriangularDimension (k+1)))
    let f (ξ : Z) (v : X × P) :=
      g (ξ,crossoverSpatialMicroscopicRightProfile k l v.1 ξ v.2)
    (∫⁻ X₀ : BandMatrix W (l+1), ∑ e : F ↪ BandEigenvalueIndex W (l+1),
      g (c⁻¹ • (orderedEigenvalues (B X₀) ∘ e),
        fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X₀) (e j))) ∂matrixLaw W (l+1)) =
      ∫⁻ ξ : Z, (S*ENNReal.ofReal (crossoverSpatialCenteredDividedPrefactor k l p)) *
        ENNReal.ofReal (‖(Matrix.vandermonde ξ).det‖^2) * crossoverSpatialDividedResponseTest k l W ξ a (f ξ) := by
  intro n c δ B S f
  let d := schurFlagRingLayout hSize hRank
  let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
  let σ := (6*((W:ℕ):ℝ≥0))⁻¹
  let G (u : ComplexUnitary R) (i : J) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  let μ := (complexUnitaryHaar R).prod (crossoverSpatialStrictMeasure k)
  let K := ENNReal.ofReal ((n/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
  let H := (crossoverSpatialPolarResponseRatio k l W)⁻¹ * crossoverSpatialCenteredHaarPinNormalization k l p
  let C := ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+1)+m) (k+1))
  let V (ξ : Z) := ENNReal.ofReal (‖(Matrix.vandermonde ξ).det‖^2)
  let b (ξ : Z) (v : (J → M) × P) := g (ξ,crossoverSpatialCanonicalGramRightProfile v.1 ξ v.2)
  let O (ξ : Z) := ∫⁻ v : ComplexUnitary R × P,
    crossoverSpatialFiniteHaarResponse d q σ δ v.1 (c • ξ) (c • v.2) * b ξ (G v.1,v.2) ∂μ
  have hO (ξ : Z) : O ξ = H * crossoverSpatialDividedResponseTest k l W ξ a (f ξ) := by
    by_cases hs : ξ ∈ E
    · have hb : Measurable (b ξ) := by
        let read (v : (J → M) × P) : (J → M) × (Z × P) := (v.1,ξ,v.2)
        have hRead : Measurable read := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
        let profile (v : (J → M) × (Z × P)) : Profile :=
          crossoverSpatialCanonicalGramRightProfile v.1 v.2.1 v.2.2
        have hProfile : Measurable profile := measurable_crossoverSpatialCanonicalGramRightProfile_joint
        let test (v : Profile) := g (ξ,v)
        have hTest : Measurable test := hg.comp (measurable_const.prodMk measurable_id)
        change Measurable (test ∘ (profile ∘ read))
        exact hTest.comp (hProfile.comp hRead)
      have he (v : X × P) : b ξ (crossoverSpatialFrameGram k l v.1,v.2) = f ξ v := by
        have hProfile : crossoverSpatialCanonicalGramRightProfile (crossoverSpatialFrameGram k l v.1) ξ v.2 =
            crossoverSpatialMicroscopicRightProfile k l v.1 ξ v.2 :=
          funext fun j ↦ funext fun i ↦ crossoverSpatialCanonicalGramRightProfile_eq_physical v.1 ξ v.2 j i
        exact congrArg (fun v ↦ g (ξ,v)) hProfile
      have h := lintegral_crossoverSpatialMicroscopicHaarResponse k l m p hp d hL hMass₀ hMassF
        ξ a (b ξ) hb (hInt ξ hs)
      change O ξ = H * crossoverSpatialDividedResponseTest k l W ξ a (fun v ↦
        b ξ (crossoverSpatialFrameGram k l v.1,v.2)) at h
      simpa only [he] using h
    · have hb (v : (J → M) × P) : b ξ v = 0 := hSupp ξ hs _
      have hf (v : X × P) : f ξ v = 0 := hSupp ξ hs _
      simp only [O,hb,mul_zero,lintegral_zero,crossoverSpatialDividedResponseTest,hf,zero_mul]
  let T := ∫⁻ X₀ : BandMatrix W (l+1), ∑ e : F ↪ BandEigenvalueIndex W (l+1),
    g (c⁻¹ • (orderedEigenvalues (B X₀) ∘ e),
      fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X₀) (e j))) ∂matrixLaw W (l+1)
  have hCoarea : T = C*S*K⁻¹*(∫⁻ ξ, V ξ*O ξ) :=
    lintegral_ringShiftedOrderedRightProfiles_eq_microscopicHaarResponse hSize hRank a g hg
  change T = _
  rw [hCoarea]
  have hProd : C*K⁻¹*H = ENNReal.ofReal (crossoverSpatialCenteredDividedPrefactor k l p) := by
    have hs : W*(l+1) = (k+1)+m := by rw [Nat.mul_comm,hSize,← hRank]
    have hn : ((W*(l+1):ℕ):ℝ) = n := by unfold n; push_cast; ring
    have h := ofReal_crossoverSpatialCenteredDividedPrefactor k l p hp hMassF
    dsimp only at h
    rw [hn,hs] at h
    exact h.symm
  have hn : 0 < n := by unfold n; positivity
  have hK₀ : K ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hFin : C*S*K⁻¹ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hK₀)
  rw [← lintegral_const_mul' _ _ hFin]
  apply lintegral_congr
  intro ξ
  rw [hO]
  calc
    _ = (S*(C*K⁻¹*H))*V ξ*crossoverSpatialDividedResponseTest k l W ξ a (f ξ) := by ac_rfl
    _ = _ := by rw [hProd]

end NHBandPoisson
