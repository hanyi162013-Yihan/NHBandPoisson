module

public import NHBandPoisson.CrossoverSpatialFiniteHaarResponse
public import NHBandPoisson.CrossoverSpatialCoareaJacobians
public import NHBandPoisson.CrossoverSpatialCoareaProfile

/-! Finite ordered marked coarea expressed in microscopic spectral and
strict triangular variables. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l m p : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "R" => F ⊕ Fin m
local notation "M" => Matrix F F ℂ
local notation "P" => FlagLowerEntry (k+1) → ℂ
local notation "Z" => F → ℂ
local notation "U" => ComplexUnitary R
local notation "W" => ((k+1)+p)
local notation "Profile" => F → J → ℝ

set_option maxHeartbeats 10500000 in
theorem lintegral_ringShiftedOrderedRightProfiles_eq_finiteHaarResponse
    {N : ℕ} (hSize : (l+1)*W = N+1) (hRank : (k+1)+m = N+1)
    (δ : J → ℂ) (g : Z × Profile → ℝ≥0∞) (hg : Measurable g) :
    let d := schurFlagRingLayout hSize hRank
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let w := ((W:ℕ):ℝ≥0)
    let σ := (6*w)⁻¹
    let B (X : BandMatrix W (l+1)) := X + Matrix.diagonal (fun i : Site W (l+1) ↦ δ i.1)
    (∫⁻ X : BandMatrix W (l+1), ∑ e : F ↪ BandEigenvalueIndex W (l+1),
      g (orderedEigenvalues (B X) ∘ e, fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
      ∂matrixLaw W (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+1)+m) (k+1)) *
        ∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P,
          ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2) *
            crossoverSpatialFiniteHaarResponse d q σ δ u z v *
            g (z,schurFlagRightBlockMassProfile d u z v)) ∂complexUnitaryHaar R := by
  intro d q w σ B
  have hw : 0 < W := by omega
  rw [lintegral_ringShiftedOrderedRightProfiles_eq_canonicalPolar hSize hRank hw δ g hg]
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+1)+m) (k+1)) * ·)
  apply lintegral_congr_ae
  filter_upwards [ae_schurFlagRingBlockMass_posDef d hw (Nat.le_add_right (k+1) p),
    ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)]
    with u hMass hPivot
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro v
  rw [crossoverSpatialFiniteHaarResponse_eq_polar d q hw δ u z v hMass hPivot]

set_option maxHeartbeats 15000000 in
theorem lintegral_ringShiftedOrderedRightProfiles_eq_microscopicHaarResponse
    {N : ℕ} (hSize : (l+1)*W = N+1) (hRank : (k+1)+m = N+1)
    (a : J → ℂ) (g : Z × Profile → ℝ≥0∞) (hg : Measurable g) :
    let n := (l+1:ℝ)*((W:ℕ):ℝ)
    let c := (((Real.sqrt n)⁻¹:ℝ):ℂ)
    let δ (i : J) := c*a i
    let d := schurFlagRingLayout hSize hRank
    let q := schurFlagRingPivots d (Nat.le_add_right (k+1) p)
    let σ := (6*((W:ℕ):ℝ≥0))⁻¹
    let B (X : BandMatrix W (l+1)) := X + Matrix.diagonal (fun i : Site W (l+1) ↦ δ i.1)
    let K := ENNReal.ofReal ((n/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
    let S := ENNReal.ofReal (n⁻¹^((k+1)+ginibreTriangularDimension (k+1)))
    let μ := (complexUnitaryHaar R).prod (crossoverSpatialStrictMeasure k)
    let G (u : U) (i : J) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
    (∫⁻ X : BandMatrix W (l+1), ∑ e : F ↪ BandEigenvalueIndex W (l+1),
      g (c⁻¹ • (orderedEigenvalues (B X) ∘ e),
        fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
      ∂matrixLaw W (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+1)+m) (k+1)) * S * K⁻¹ *
        ∫⁻ ξ : Z, ENNReal.ofReal (‖(Matrix.vandermonde ξ).det‖^2) *
          ∫⁻ v : U × P, crossoverSpatialFiniteHaarResponse d q σ δ v.1 (c • ξ) (c • v.2) *
            g (ξ,crossoverSpatialCanonicalGramRightProfile (G v.1) ξ v.2) ∂μ := by
  intro n c δ d q σ B K S μ G
  let ν := complexUnitaryHaar R
  let ρ := crossoverSpatialStrictMeasure k
  let h (p : Z × Profile) := g (c⁻¹ • p.1,p.2)
  have hh : Measurable h := hg.comp (((continuous_id.const_smul c⁻¹).measurable.comp measurable_fst).prodMk measurable_snd)
  change (∫⁻ X : BandMatrix W (l+1), ∑ e : F ↪ BandEigenvalueIndex W (l+1),
      h (orderedEigenvalues (B X) ∘ e, fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X) (e j)))
      ∂matrixLaw W (l+1)) = _
  rw [lintegral_ringShiftedOrderedRightProfiles_eq_finiteHaarResponse hSize hRank δ h hh]
  let f (p : U × (Z × P)) := crossoverSpatialFiniteHaarResponse d q σ δ p.1 p.2.1 p.2.2 *
    h (p.2.1,schurFlagRightBlockMassProfile d p.1 p.2.1 p.2.2)
  have hf : Measurable f := (measurable_crossoverSpatialFiniteHaarResponse d q σ δ).mul
    (hh.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_schurFlagRightBlockMassProfile_joint d)))
  let V (z : Z) := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)
  have hV : Measurable V := by
    have h : Continuous (Matrix.vandermonde : Z → Matrix F F ℂ) :=
      continuous_matrix fun i j ↦ (continuous_apply i).pow _
    exact (h.matrix_det.norm.pow 2).measurable.ennreal_ofReal
  let H (p : U × Z) := ∫⁻ v : P, f (p.1,p.2,v)
  let read : (U × Z) × P → U × (Z × P) := MeasurableEquiv.prodAssoc
  have hRead : Measurable read := MeasurableEquiv.prodAssoc.measurable
  have hH : Measurable H := (hf.comp hRead).lintegral_prod_right'
  let I (z : Z) := ∫⁻ u : U, H (u,z) ∂ν
  have hI : Measurable I := (hH.comp measurable_swap).lintegral_prod_right'
  have hSwap :
      (∫⁻ u : U, (∫⁻ z : Z, ∫⁻ v : P, V z * crossoverSpatialFiniteHaarResponse d q σ δ u z v *
        h (z,schurFlagRightBlockMassProfile d u z v)) ∂ν) =
      ∫⁻ z : Z, V z * I z := by
    have h₁ (u : U) (z : Z) :
        (∫⁻ v : P, V z * crossoverSpatialFiniteHaarResponse d q σ δ u z v *
          h (z,schurFlagRightBlockMassProfile d u z v)) = V z * H (u,z) := by
      simp_rw [mul_assoc]
      exact lintegral_const_mul'' _ (hf.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aemeasurable
    simp_rw [h₁]
    have hs : Measurable (fun p : U × Z ↦ V p.2 * H p) := (hV.comp measurable_snd).mul hH
    rw [lintegral_lintegral_swap hs.aemeasurable]
    apply lintegral_congr
    intro z
    exact lintegral_const_mul'' _ (hH.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [hSwap]
  have hN : 0 < n := by unfold n; positivity
  have hC : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hN)).ne'
  have hK : K ≠ 0 := (ENNReal.ofReal_pos.mpr (by unfold n; positivity)).ne'
  have hKF : K ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_crossoverSpatialMicroscopicSpectralScale hN I hI]
  let b (ξ : Z) (v : U × P) :=
    crossoverSpatialFiniteHaarResponse d q σ δ v.1 (c • ξ) (c • v.2) *
      g (ξ,crossoverSpatialCanonicalGramRightProfile (G v.1) ξ v.2)
  let O (ξ : Z) := ∫⁻ v, b ξ v ∂μ
  have hPoint (ξ : Z) (v : U × P) : f (v.1,c • ξ,c • v.2) = b ξ v := by
    unfold f b h
    dsimp only
    have hP : schurFlagRightBlockMassProfile d v.1 (c • ξ) (c • v.2) =
        crossoverSpatialCanonicalGramRightProfile (G v.1) ξ v.2 :=
      schurFlagRightBlockMassProfile_microscopic_eq_gram d v.1 hC ξ v.2
    rw [smul_smul,inv_mul_cancel₀ hC,one_smul,hP]
  have hBs (ξ : Z) : Measurable (b ξ) := by
    let r (v : U × P) : U × (Z × P) := (v.1,c • ξ,c • v.2)
    have hr : Measurable r := measurable_fst.prodMk
      (measurable_const.prodMk ((continuous_id.const_smul c).measurable.comp measurable_snd))
    have he : b ξ = f ∘ r := funext fun v ↦ (hPoint ξ v).symm
    rw [he]
    exact hf.comp hr
  have hStrict (ξ : Z) : K * I (c • ξ) = O ξ := by
    change K * (∫⁻ u, H (u,c • ξ) ∂ν) = _
    have hh : AEMeasurable (fun u : U ↦ H (u,c • ξ)) ν :=
      (hH.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [← lintegral_const_mul'' K hh]
    unfold O
    rw [lintegral_prod _ (hBs ξ).aemeasurable]
    apply lintegral_congr
    intro u
    have hF : Measurable (fun t : P ↦ f (u,c • ξ,t)) :=
      hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have h := lintegral_crossoverSpatialMicroscopicStrictScale hN _ hF
    change K * H (u,c • ξ) = ∫⁻ v, f (u,c • ξ,c • v) ∂ρ at h
    have hb (v : P) : f (u,c • ξ,c • v) = b ξ (u,v) := hPoint ξ (u,v)
    simpa only [hb] using h
  have hInv (ξ : Z) : I (c • ξ) = K⁻¹ * O ξ := by
    rw [← hStrict,← mul_assoc,ENNReal.inv_mul_cancel hK hKF,one_mul]
  have hO : Measurable O := by
    have hEq : O = fun ξ ↦ K * I (c • ξ) := funext fun ξ ↦ (hStrict ξ).symm
    rw [hEq]
    exact (hI.comp (continuous_id.const_smul c).measurable).const_mul K
  change ENNReal.ofReal (schurFlagReferenceVolumeFactor ((k+1)+m) (k+1)) *
    (S * ∫⁻ ξ, V ξ * I (c • ξ)) = _ * ∫⁻ ξ, V ξ * O ξ
  simp_rw [hInv,show ∀ ξ, V ξ*(K⁻¹*O ξ) = K⁻¹*(V ξ*O ξ) from fun ξ ↦ by ac_rfl]
  have hvO : Measurable (fun ξ : Z ↦ V ξ*O ξ) := hV.mul hO
  rw [lintegral_const_mul'' K⁻¹ hvO.aemeasurable]
  ac_rfl

end NHBandPoisson
