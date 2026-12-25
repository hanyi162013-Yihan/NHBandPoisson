module

public import NHBandPoisson.CrossoverRadialMixedSectors
public import NHBandPoisson.CrossoverPhysicalSpatialKernelContinuity
public import NHBandPoisson.GinibreRingFrameSiteRows
public import NHBandPoisson.GinibreSpecialRadialExpansion
public import NHBandPoisson.CrossoverCenterExactPhysicalSource
public import NHBandPoisson.CrossoverSpatialCanonicalGramPinWeight

/-! Exact sitewise replacement for the original spatial Schur radial integral.
Pairs outside the chosen angular chart retain their original radial law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal ENNReal Matrix.Norms.Elementwise ComplexOrder

namespace NHBandPoisson

variable {k l p : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "Slot" => Fin p → Option (F×F)
local notation "V" => Matrix (J×F) F ℂ
local notation "N" => Matrix (J×F) (Fin ((k+1)*l)) ℂ

def crossoverBulkOrdinaryRadialSiteTest (w : ℝ) (n : ℕ) (z : F→ℂ) (Y : J→U) (i : J) (a : Slot) : ℂ :=
  ∫ R, (ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i)^n * ginibreRadialMonomial a R
    ∂ginibreScaledWishartLaw w (k+1) (k+1)

theorem ginibreRingOrdinaryRedistributedFactor_eq_const_radial
    (z : F→ℂ) (R : J→M) (Y : J→U) (i : J) :
    ginibreRingOrdinaryRedistributedFactor z R Y i =
      ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R i) Y i := rfl

set_option maxHeartbeats 3000000 in
theorem integrable_crossoverBulkOrdinaryRadialSiteTest (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (Y : J→U) (i : J) (a : Slot)
    {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e) :
    Integrable (fun R : M ↦ (ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i)^n *
      ginibreRadialMonomial a R) (ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1)) := by
  let Δ := ((e^2:ℝ):ℂ) • (1:M)
  have hInt := (integrable_ginibreWishart_tilted_monomial (Nat.succ_pos k) w hw n Δ a).norm
  refine hInt.mono' ?_ ?_
  · have hCont : Continuous (fun R : M ↦ ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i) := by
      unfold ginibreRingOrdinaryRedistributedFactor ginibreFormalOrdinaryMatrix
      exact (continuous_const.matrix_fromBlocks
        ((continuous_id.matrix_mul continuous_const).neg) continuous_const continuous_const).matrix_det
    exact ((hCont.pow n).mul (differentiable_ginibreRadialMonomial a).continuous).aestronglyMeasurable
  · filter_upwards [ae_ginibreScaledWishartLaw_posDef_of_le (k:=k+1) w hw le_rfl] with R hR
    have hΔ : Δ.PosSemidef := Matrix.PosSemidef.one.smul
      (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩)
    have hDet := (hR.posSemidef.add hΔ).det_nonneg
    have h := norm_det_ginibreRingOrdinary_redistributed_le hL z (fun _ ↦ R) Y i hR.posSemidef he hz
    change ‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i‖≤_ at h
    have hExp : Real.exp (-ginibreRingAngularGap Y i/18)≤1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [(ginibreRingAngularGap_range Y i).1])
    have hOrd : ‖ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i‖≤‖(R+Δ).det‖ := by
      exact (h.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hExp)
        (Complex.nonneg_iff.mp hR.posSemidef.det_nonneg).1))).trans (Complex.re_le_norm _)
    simpa only [norm_mul,norm_pow] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hOrd n) (norm_nonneg (ginibreRadialMonomial a R))

def crossoverBulkRegularRadialSitePrefactor (w : ℝ) (n : ℕ) (z : F→ℂ) (Y : J→U) (i : J) : ℂ :=
  ((ginibreWishartTiltMass w (k+1) n).toReal:ℂ) * (ginibreRingRadialAngularFactor Y i).det^n *
    Complex.exp ((w:ℂ)*(ginibreRingRadialShift z Y i).trace)

theorem crossoverBulkOrdinaryRadialSiteTest_eq_regular (w : ℝ) (hw : 0<w) (n : ℕ) (z : F→ℂ)
    (Y : J→U) (i : J) (a : Slot) (hInv : IsUnit (ginibreRingAngularLower Y i).det) :
    crossoverBulkOrdinaryRadialSiteTest w n z Y i a =
      crossoverBulkRegularRadialSitePrefactor w n z Y i *
        ginibreNormalizedRadialTest w n (ginibreRingRadialShift z Y i) (ginibreRadialMonomial a) := by
  let Ξ := ginibreRingRadialShift z Y i
  let Γ := ginibreRingRadialAngularFactor Y i
  let m := (ginibreWishartTiltMass w (k+1) n).toReal
  have hm₀ : ginibreWishartTiltMass w (k+1) n ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (complexWishartDeterminantTiltMass_ne_zero _ _)
  have hmT : ginibreWishartTiltMass w (k+1) n ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
  have hm : 0<m := ENNReal.toReal_pos hm₀ hmT
  have hExp : Complex.exp ((w:ℂ)*Ξ.trace)*Complex.exp (-(w:ℂ)*Ξ.trace)=1 := by
    rw [← Complex.exp_add,show (w:ℂ)*Ξ.trace+-(w:ℂ)*Ξ.trace=0 by ring,Complex.exp_zero]
  unfold crossoverBulkOrdinaryRadialSiteTest crossoverBulkRegularRadialSitePrefactor ginibreNormalizedRadialTest
  simp_rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift _ _ _ _ hInv,mul_pow,mul_assoc]
  rw [integral_const_mul]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  let I := ∫ R : M, (R+Ξ).det^n*ginibreRadialMonomial a R ∂ginibreScaledWishartLaw w (k+1) (k+1)
  change Γ.det^n*I = (m:ℂ)*(Γ.det^n*(Complex.exp ((w:ℂ)*Ξ.trace)*
    ((m:ℂ)⁻¹*(Complex.exp (-(w:ℂ)*Ξ.trace)*I))))
  calc
    _ = ((m:ℂ)*(m:ℂ)⁻¹)*(Complex.exp ((w:ℂ)*Ξ.trace)*Complex.exp (-(w:ℂ)*Ξ.trace))*
        Γ.det^n*I := by rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne'),hExp,one_mul,one_mul]
    _ = _ := by ring

def crossoverBulkSpatialRadialCoefficients (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : V) (V₀ : N) (Y : J→U) (θ : J×(F×F)→Option (F×F)) : ℂ :=
  (ginibreSpecialRadialChoicesMatrix
    (ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q V₀ V₀ T
      (Matrix.diagonal (fun i : J×F ↦ -(ε:ℂ)*a i.1))) z
    (fun i ↦ (ginibreRingBlockRows V₀ i)ᴴ) (ginibreRingBlockRows V₀)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q V₀)
    (fun i ↦ (Y i).val) (fun i ↦ (Y i).valᴴ) θ).det

theorem ginibreRingSpatialSpecialRadialFactor_eq_radial_monomials
    (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ) (Q : V) (V₀ : N) (R : J→M) (Y : J→U) :
    let c := crossoverBulkSpatialRadialCoefficients z T a ε Q V₀ Y
    ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ R Y =
      ∑ θ,c θ*∏ i,ginibreRadialMonomial (ginibreSpecialRadialMonomialSlots θ i) (R i) := by
  intro c
  unfold ginibreRingSpatialSpecialRadialFactor
  simp_rw [ginibreRingAmplitudeBlock_crossGram]
  exact det_ginibreFormalSpecialMatrix_radial_monomials _ _ _ _ _ _ _ _

set_option maxHeartbeats 4500000 in
theorem integral_crossoverBulkSpatialRadial_eq_siteTests (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : V) (V₀ : N) (Y : J→U) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e) :
    let c := crossoverBulkSpatialRadialCoefficients z T a ε Q V₀ Y
    (∫ R : J→M, ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ R Y *
        ∏ i, (ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) =
      ∑ θ,c θ*∏ i,crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i
        (ginibreSpecialRadialMonomialSlots θ i) := by
  classical
  intro c
  let μ := ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1)
  let _ : IsProbabilityMeasure μ := by
    have h : Measurable (fun R : M ↦ ((w:ℝ)⁻¹:ℝ) • R) := measurable_const_smul _
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw (k+1) (k+1)) h.aemeasurable).mpr
      inferInstance
  let X := J×(F×F)→Option (F×F)
  let f (θ : X) (i : J) (R : M) := (ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ R) Y i)^n *
    ginibreRadialMonomial (ginibreSpecialRadialMonomialSlots θ i) R
  have hI (θ : X) (i : J) : Integrable (f θ i) μ :=
    integrable_crossoverBulkOrdinaryRadialSiteTest hL w hw n z Y i _ he hz
  have hPoint (R : J→M) : ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ R Y *
      (∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n) =
      ∑ θ,c θ*∏ i,f θ i (R i) := by
    rw [ginibreRingSpatialSpecialRadialFactor_eq_radial_monomials z T a ε Q V₀ R Y,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro θ _
    rw [mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [ginibreRingOrdinaryRedistributedFactor_eq_const_radial z R Y i]
    exact mul_comm _ _
  change (∫ R : J→M, _ ∂Measure.pi (fun _ ↦ μ)) = _
  simp_rw [hPoint]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_fintype_prod_eq_prod]
    rfl
  · intro θ _
    exact (Integrable.fintype_prod (hI θ)).const_mul _

set_option maxHeartbeats 3600000 in
theorem integral_crossoverBulkSpatialRadial_eq_contour_sectors (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : V) (V₀ : N) (Y : J→U) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (G : Finset J) (hG : ∀ i∈G,IsUnit (ginibreRingAngularLower Y i).det) :
    let c := crossoverBulkSpatialRadialCoefficients z T a ε Q V₀ Y
    let A := ginibreSpecialRadialMonomialSlots (L:=l+1) (k:=k+1)
    let Ξ := ginibreRingRadialShift z Y
    (∫ R : J→M,ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ R Y *
        ∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) =
      (∏ i∈G,crossoverBulkRegularRadialSitePrefactor (w:ℝ) n z Y i) *
      ∑ D ∈ G.powerset,∑ θ,
        (c θ * (∏ i∈Finset.univ \ G,crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i (A θ i)) *
          ∏ i∈G \ D, ∫ R,ginibreRadialMonomial (A θ i) (R-Ξ i)
            ∂ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1)) *
        ∏ i∈D,crossoverRadialContourDifference (w:ℝ) n (Ξ i) (A θ i) := by
  classical
  intro c A Ξ
  rw [integral_crossoverBulkSpatialRadial_eq_siteTests hL w hw n z T a ε Q V₀ Y he hz]
  let X := J×(F×F)→Option (F×F)
  let F₁ (θ : X) (i : J) := crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i (A θ i)
  let F₂ (i : J) := crossoverBulkRegularRadialSitePrefactor (w:ℝ) n z Y i
  let M₀ (θ : X) (i : J) := ginibreNormalizedRadialTest (w:ℝ) n (Ξ i) (ginibreRadialMonomial (A θ i))
  let M₁ (θ : X) (i : J) := ∫ R,ginibreRadialMonomial (A θ i) (R-Ξ i)
    ∂ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1)
  let E (θ : X) (i : J) := crossoverRadialContourDifference (w:ℝ) n (Ξ i) (A θ i)
  have hProd (θ : X) : (∏ i,F₁ θ i)=
      (∏ i∈Finset.univ \ G,F₁ θ i) * (∏ i∈G,F₂ i) * (∏ i∈G,M₀ θ i) := by
    rw [← Finset.prod_sdiff (f:=F₁ θ) (Finset.subset_univ G),mul_assoc,← Finset.prod_mul_distrib]
    refine congrArg ((∏ i∈Finset.univ \ G,F₁ θ i) * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
    exact crossoverBulkOrdinaryRadialSiteTest_eq_regular (w:ℝ) hw n z Y i (A θ i) (hG i hi)
  have hExpansion (θ : X) : (∏ i∈G,M₀ θ i) =
      ∑ D ∈ G.powerset,(∏ i∈D,E θ i) * ∏ i∈G \ D,M₁ θ i :=
    prod_ginibreNormalizedRadialTest_expand_sectors G (w:ℝ) n Ξ (A θ)
  change (∑ θ,c θ*∏ i,F₁ θ i) = (∏ i∈G,F₂ i) *
    ∑ D ∈ G.powerset,∑ θ,(c θ*(∏ i∈Finset.univ \ G,F₁ θ i)*(∏ i∈G \ D,M₁ θ i)) *
      ∏ i∈D,E θ i
  simp_rw [hProd,hExpansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
  ring

theorem ginibreRingRedistributedIntegrand_canonicalGram_eq_physical (x :
      GinibreHermitianComponent (k+1)→RingIncrements (l+1))
    (z : F→ℂ) (A : M) (R : J→M) (Y : J→U) (n : ℕ) :
    let G := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := crossoverSpatialPhysicalAmplitudeFrame x
    let V₀ := crossoverSpatialPhysicalComplement x
    ginibreRingRedistributedIntegrand z A (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) R Y n =
      ginibreRingSpatialSpecialRadialFactor z (fun _ ↦ A) 0 0 Q V₀ R Y *
        ∏ i, (ginibreRingOrdinaryRedistributedFactor z R Y i)^n := by
  intro G Q V₀
  obtain ⟨_,hProj,hInv,hGram⟩ := ginibreCanonicalConeFrame_aligned x
  have h₀ : V₀*V₀ᴴ+Q*Qᴴ=1 := (crossoverSpatialPhysicalComplement_grams x).2
  have h := (ginibreSpatialPinFactors_eq_of_site_grams _ _ _ _ hProj h₀ hInv hGram
    z (fun _ ↦ A) 0 0 R Y).2
  rw [ginibreRingSpatialSpecialRadialFactor_const_zero,ginibreRingSpatialSpecialRadialFactor_const_zero] at h
  rw [ginibreRingSpatialSpecialRadialFactor_const_zero]
  change ginibreRingSpecialRadialFactor z A (ginibreGramBlockAmplitude G) (ginibreGramBlockComplement G) R Y *
      (∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n) = _
  rw [h]

end NHBandPoisson
