module

public import NHBandPoisson.GinibreOutsideChartSourceIntegral

/-! The absolute radial and angular failures can be integrated in the
upper Schur entries with the same geometric source radius. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "A" => F ⊕ Fin m
local notation "P" => Fin (k*l)
local notation "I" => J × F
local notation "Haar" => ComplexUnitary F
local notation "T" => FlagLowerEntry k → ℂ

def ginibreOutsideChartAngularRadialEnvelope (k L W p : ℕ) (t ε δAngle : ℝ) : ℝ≥0∞ :=
  ginibreWishartRadialFailureEnvelope k L W p ε*(ginibreHaarGaussianStepEnvelope k (2*t))^(L-1) +
    ginibreWishartRadialMomentEnvelope k L p*ENNReal.ofReal (Real.exp (-t*δAngle))*
      (ginibreHaarGaussianStepEnvelope k t)^(L-1)

theorem ginibreOutsideChartAngularRadialEnvelope_ne_top
    (k L W p : ℕ) (t ε δAngle : ℝ) :
    ginibreOutsideChartAngularRadialEnvelope k L W p t ε δAngle≠⊤ := by
  unfold ginibreOutsideChartAngularRadialEnvelope ginibreWishartRadialFailureEnvelope
    ginibreWishartRadialMomentEnvelope ginibreHaarGaussianStepEnvelope
  dsimp only
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩))))))
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩

set_option maxHeartbeats 2400000 in
theorem lintegral_ginibreRingRedistributed_outsideSite_source_le
    (hL : 3≤l+1) (hk : 0<k) (hn : 0<n)
    (d : A≃Site (k+n) (l+1)) (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (u : ComplexUnitary A) (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B₀ : J→M) (hU : Uᴴ*U=1)
    (hB : ∀ i,(B₀ i).PosDef ∧ B₀ i*B₀ i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=B₀ i a b)
    (hV : ∀ r,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns u) r).det≠0)
    (hC : ∀ i,(schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ)
    {e δ qMax c ε δAngle : ℝ}
    (he : 0≤e) (he₁ : e≤1) (hz : ∀ a,‖z a‖≤e) (hδ : 0<δ)
    (heq : e^2≤qMax) (hc : 0<c) (hc' : c≤ginibreRingRadialAngularRate k δ qMax)
    (hε : 0<ε) (hε₁ : ε<1) (B₁ : Set M) (hMeas : MeasurableSet B₁)
    (hInclude : ∀ S : M,S.IsHermitian → S∈ginibreWishartRadialFailure (e^2+δ) → S∈B₁)
    (hRadialMass : ginibreScaledWishartLaw ((k+n:ℕ):ℝ) (k+n) k B₁ ≤
      ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ))))
    (hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2)
    (hWidth : 4*(2*ginibreRingSpecialDimension k l)≤k+n)
    (hWidthSource : 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ)) :
    let W := k+n
    let qᵣ := e^2
    let q := ginibreSchurGeometricSquaredRadius z
    let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
    let G := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
    let B := ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
      (1+qᵣ)^(2*ginibreRingSpecialDimension k l)
    let α (v : T) := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)
    let H := ginibreOutsideChartAngularRadialEnvelope k (l+1) W
      (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε δAngle
    let Fail (Y : J→Haar) : Set (J→M) :=
      {X | (∃ i,ginibreShiftedRadialField qᵣ X i∈B₁) ∨
        Y∈ginibreAngularFieldFailure δAngle}
    (∫⁻ v : T, ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)) *
      (∫⁻ Y : J→Haar,∫⁻ X : J→M, (Fail Y).indicator
        (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z
          (schurFlagUpperOfSpectral z v) Q U X Y n‖) X
            ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)))≤
      ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G))*
        (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
        (ginibreAlignedWishartMass (W:ℝ) qᵣ k n)^(l+1)*H := by
  intro W qᵣ q v₀ G B α H Fail
  let R := (ginibreAlignedWishartMass (W:ℝ) qᵣ k n)^(l+1)
  let M₀ (v : T) := ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)*
    ginibreRingSpecialEnvelopeScale k l qᵣ (α v))
  let E := ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G))*
    (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))
  have hMass (i : J) : (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef := by
    have hi := (hB i).1
    rw [← (hB i).2.1]
    simpa only [hi.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self (B₀ i) (Matrix.mulVec_injective_iff_isUnit.mpr hi.isUnit)
  have hFrame := lintegral_ginibreRingSpecialEnvelope_source_le_frame d p (show 0<k+n by omega)
    hk hWidthSource (schurFlagUnitaryColumns u) z (schurFlagUnitaryColumns_gram u) hV
      hMass hC (sq_nonneg e)
  have hSrc : (∫⁻ v,M₀ v)≤E := hFrame
  have hR : R≠⊤ := by
    exact ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _)
  have hH : H≠⊤ := ginibreOutsideChartAngularRadialEnvelope_ne_top _ _ _ _ _ _ _
  let J₀ (v : T) := ∫⁻ Y : J→Haar,∫⁻ X : J→M, (Fail Y).indicator
    (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z
      (schurFlagUpperOfSpectral z v) Q U X Y n‖) X
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
      ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  have hPoint (v : T) :
      ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G))*J₀ v≤M₀ v*(R*H) := by
    have h := lintegral_ginibreRingRedistributed_outsideSite_le (δAngle := δAngle) hL hk hn d u Q U B₀ hU hB z
      (schurFlagUpperOfSpectral z v) he he₁ hz hδ heq hc hc' hε hε₁ B₁ hMeas
      hInclude hRadialMass hPenalty hWidth
    have h' : (∫⁻ Y : J→Haar,∫⁻ X : J→M, (Fail Y).indicator
        (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z
          (schurFlagUpperOfSpectral z v) Q U X Y n‖) X
            ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F))≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l qᵣ (α v))*R*H := by
      simpa only [H,ginibreOutsideChartAngularRadialEnvelope,Nat.add_sub_cancel] using h
    refine (mul_le_mul' le_rfl h').trans_eq ?_
    unfold M₀
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  change (∫⁻ v : T,ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G))*J₀ v)≤_
  calc
    _ ≤ ∫⁻ v : T,M₀ v*(R*H) := lintegral_mono hPoint
    _ = (∫⁻ v : T,M₀ v)*(R*H) := lintegral_mul_const' _ _ (ENNReal.mul_ne_top hR hH)
    _ ≤ _ := (mul_le_mul' hSrc le_rfl).trans_eq (by unfold E R; ac_rfl)

theorem lintegral_ginibreRingRedistributed_outside_source_le
    (hL : 3≤l+1) (hk : 0<k) (hn : 0<n)
    (d : A≃Site (k+n) (l+1)) (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (u : ComplexUnitary A) (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B₀ : J→M) (hU : Uᴴ*U=1)
    (hB : ∀ i,(B₀ i).PosDef ∧ B₀ i*B₀ i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=B₀ i a b)
    (hV : ∀ r,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) (schurFlagUnitaryColumns u) r).det≠0)
    (hC : ∀ i,(schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).PosDef)
    (z : F→ℂ)
    {e δ qMax c ε δAngle : ℝ}
    (he : 0≤e) (he₁ : e≤1) (hz : ∀ a,‖z a‖≤e) (hδ : 0<δ)
    (heq : e^2≤qMax) (hc : 0<c) (hc' : c≤ginibreRingRadialAngularRate k δ qMax)
    (hε : 0<ε) (hε₁ : ε<1) (hCone : (k:ℝ)*(4*ε)≤1-(e^2+δ))
    (hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2))≤ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2)
    (hWidth : 4*(2*ginibreRingSpecialDimension k l)≤k+n)
    (hWidthSource : 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ)) :
    let W := k+n
    let qᵣ := e^2
    let q := ginibreSchurGeometricSquaredRadius z
    let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
    let G := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
    let B := ginibreRingSpecialEnvelopeBase k^(ginibreRingSpecialDimension k l)*
      (1+qᵣ)^(2*ginibreRingSpecialDimension k l)
    let α (v : T) := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (schurFlagUpperOfSpectral z v)
    let H := ginibreOutsideChartAngularRadialEnvelope k (l+1) W
      (2*ginibreRingSpecialDimension k l) (c*(n:ℝ)) ε δAngle
    let Fail (Y : J→Haar) : Set (J→M) :=
      {X | ginibreShiftedRadialField qᵣ X∈ginibreRadialFieldFailure (qᵣ+δ) ∨
        Y∈ginibreAngularFieldFailure δAngle}
    (∫⁻ v : T, ENNReal.ofReal (Real.exp (-(W:ℝ)*α v-(W:ℝ)*G)) *
      (∫⁻ Y : J→Haar,∫⁻ X : J→M, (Fail Y).indicator
        (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z
          (schurFlagUpperOfSpectral z v) Q U X Y n‖) X
            ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
        ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)))≤
      ENNReal.ofReal (B*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)-((W:ℝ)-v₀*q)*G))*
        (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k))*
        (ginibreAlignedWishartMass (W:ℝ) qᵣ k n)^(l+1)*H := by
  apply lintegral_ginibreRingRedistributed_outsideSite_source_le hL hk hn d p u Q U B₀ hU hB
    hV hC z (δAngle:=δAngle) he he₁ hz hδ heq hc hc' hε hε₁
    (ginibreWishartRadialFailure (e^2+δ)) (measurableSet_ginibreWishartRadialFailure _)
    (fun _ _ hx ↦ hx) ?_ hPenalty hWidth hWidthSource
  exact measure_ginibreWishartRadialFailure_le (k+n) (Nat.add_pos_left hk n) hε hε₁ hCone

end NHBandPoisson
