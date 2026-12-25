module

public import NHBandPoisson.GinibreOutsideChartRadialTube
public import NHBandPoisson.GinibreHaarGaussianStep

/-! The absolute conditional determinant integral outside the radial and angular charts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "Amplitude" => J × F
local notation "P" => Fin (k*l)
local notation "Ambient" => F ⊕ Fin m
local notation "Haar" => ComplexUnitary F

def ginibreRadialFieldFailure (b : ℝ) : Set (J → M) :=
  {S | ∃ i, S i∈ginibreWishartRadialFailure b}

def ginibreAngularFieldFailure (δ : ℝ) : Set (J → Haar) :=
  {Y | ∃ i, δ ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)}

private theorem measurableSet_ginibreRadialFieldFailure (b : ℝ) :
    MeasurableSet (ginibreRadialFieldFailure (k:=k) (l:=l) b) := by
  have h : ginibreRadialFieldFailure (k:=k) (l:=l) b =
      ⋃ i : J, (fun S : J → M ↦ S i) ⁻¹' ginibreWishartRadialFailure b := by
    ext S
    simp [ginibreRadialFieldFailure]
  rw [h]
  exact MeasurableSet.iUnion (fun i ↦ measurable_pi_apply i (measurableSet_ginibreWishartRadialFailure b))

private theorem measurable_ginibreAngularEnergy_at (i : J) :
    Measurable (fun Y : J → Haar ↦ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) := by
  have hA : Continuous (fun V : Haar ↦ V.val-(1:M)) := continuous_subtype_val.sub continuous_const
  have hC : Continuous (fun V : Haar ↦ ginibreAngularStepEnergy V) :=
    Complex.continuous_re.comp (hA.matrix_conjTranspose.matrix_mul hA).matrix_trace
  exact hC.measurable.comp (((measurable_pi_apply i).inv).mul (measurable_pi_apply _))

theorem measurableSet_ginibreAngularFieldFailure (δ : ℝ) :
    MeasurableSet (ginibreAngularFieldFailure (k:=k) (l:=l) δ) := by
  have h : ginibreAngularFieldFailure (k:=k) (l:=l) δ =
      ⋃ i : J, {Y : J → Haar | δ ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)} := by
    ext Y
    simp [ginibreAngularFieldFailure]
  rw [h]
  exact MeasurableSet.iUnion (fun i ↦ measurableSet_le measurable_const (measurable_ginibreAngularEnergy_at i))

private theorem measurable_ginibreAngularGaussianWeight (t : ℝ) :
    Measurable (fun Y : J → Haar ↦ ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))) := by
  have h (i : J) : Measurable (fun Y : J → Haar ↦ ginibreRingAngularGap Y i) := by
    simp_rw [ginibreRingAngularGap_eq_energies]
    exact (measurable_ginibreAngularEnergy_at _).add (measurable_ginibreAngularEnergy_at i)
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp ((Finset.measurable_sum _ fun i _ ↦ h i).const_mul (-t)))

def ginibreHaarGaussianStepEnvelope (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1)*t^(-(((k*k:ℕ):ℝ)/2)))

def ginibreWishartRadialFailureEnvelope (k L W p : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  let c := 4*(k:ℝ)^2
  let r := ginibreWishartTwoSidedRate ε
  ((L:ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*(k:ℝ)*(p:ℝ))))^(1/2:ℝ) *
    ((L:ℝ≥0∞)*(ENNReal.ofReal (c*Real.exp (-r*(W:ℝ)/2))*(1+ENNReal.ofReal c)^(L-1)))^(1/2:ℝ)

def ginibreWishartRadialMomentEnvelope (k L p : ℕ) : ℝ≥0∞ :=
  (L:ℝ≥0∞)*ENNReal.ofReal (Real.exp (2*(k:ℝ)*(p:ℝ)))

set_option maxHeartbeats 7700000 in
/-- Before the frame and triangular source are integrated, the outside-chart
contribution has the exact aligned radial normalization and the Gaussian angular order. -/
theorem lintegral_ginibreRingRedistributed_outsideSite_le (hL : 3 ≤ l+1) (hk : 0 < k) (hn : 0 < n)
    (d : Ambient ≃ Site (k+n) (l+1)) (u : ComplexUnitary Ambient)
    (Q : Matrix Amplitude F ℂ) (U : Matrix Amplitude P ℂ) (B₀ : J → M) (hU : Uᴴ*U=1)
    (hB : ∀ i, (B₀ i).PosDef ∧ B₀ i*B₀ i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B₀ i a b)
    (z : F → ℂ) (A : M)
    {e δ qMax c ε δAngle : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hc : 0 < c) (hc' : c ≤ ginibreRingRadialAngularRate k δ qMax)
    (hε : 0 < ε) (hε₁ : ε < 1) (B₁ : Set M) (hMeas : MeasurableSet B₁)
    (hInclude : ∀ S : M,S.IsHermitian → S∈ginibreWishartRadialFailure (e^2+δ) → S∈B₁)
    (hMass : ginibreScaledWishartLaw ((k+n:ℕ):ℝ) (k+n) k B₁ ≤
      ENNReal.ofReal (4*(k:ℝ)^2*Real.exp (-ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ))))
    (hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2)) ≤ ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2)
    (hWidth : 4*(2*ginibreRingSpecialDimension k l) ≤ k+n) :
    let W := k+n
    let q := e^2
    let p := 2*ginibreRingSpecialDimension k l
    let t := c*(n:ℝ)
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    (∫⁻ Y : J → Haar,
      (∫⁻ X : J → M,
        {X : J → M | (∃ i, ginibreShiftedRadialField q X i∈B₁) ∨
            Y∈ginibreAngularFieldFailure δAngle}.indicator
          (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖) X
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k))
      ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)) ≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
      (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1) *
      (ginibreWishartRadialFailureEnvelope k (l+1) W p ε*(ginibreHaarGaussianStepEnvelope k (2*t))^l +
        ginibreWishartRadialMomentEnvelope k (l+1) p*ENNReal.ofReal (Real.exp (-t*δAngle))*
          (ginibreHaarGaussianStepEnvelope k t)^l) := by
  classical
  intro W q p t α
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k)
  let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
  let μH := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let Fail := {S : J→M | ∃ i,S i∈B₁}
  let Outside := ginibreAngularFieldFailure (k:=k) (l:=l) δAngle
  let T := ginibreShiftedRadialField (k:=k) (l:=l) q
  let γ := t*(8*(k:ℝ)^2)
  let a := ENNReal.ofReal (Real.exp γ)
  let mark (S : J → M) := ENNReal.ofReal ((1+‖S‖)^p)
  let weight (S : J → M) := ∏ i, ginibreFailureWeight B₁ a (S i)
  let V (S : J → M) := mark S*weight S
  let core (Y : J → Haar) := ENNReal.ofReal (Real.exp (-t*(∑ i, ginibreRingAngularGap Y i)))
  let fBad : (J → M) → ℝ≥0∞ := Fail.indicator (fun _ ↦ 1)
  let c₀ := ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
    (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1)
  let rBad := ginibreWishartRadialFailureEnvelope k (l+1) W p ε
  let rGood := ginibreWishartRadialMomentEnvelope k (l+1) p
  have ht : 0 < t := mul_pos hc (by exact_mod_cast hn)
  have hkw : k ≤ W := by dsimp [W]; omega
  have hFail : MeasurableSet Fail := by
    rw [show Fail=⋃ i : J,(fun S : J→M ↦ S i)⁻¹' B₁ from by ext S; simp [Fail]]
    exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) hMeas
  have hOutside : MeasurableSet Outside := measurableSet_ginibreAngularFieldFailure _
  have hfBad : Measurable fBad := measurable_const.indicator hFail
  have hCore : Measurable core := measurable_ginibreAngularGaussianWeight t
  have hBad : (∫⁻ S, Fail.indicator V S ∂ν) ≤ rBad := by
    have h := lintegral_ginibreWishart_weightedFailure_mark_le (I:=J) W hk hkw p hWidth hε hε₁
      hMeas hMass hPenalty
    simpa only [Fintype.card_fin,V,mark,weight,Fail,ν,rBad,ginibreWishartRadialFailureEnvelope,a,γ,t] using h
  have hGood : (∫⁻ S, Failᶜ.indicator V S ∂ν) ≤ rGood := by
    refine (lintegral_mono (g:=mark) ?_).trans ?_
    · intro S
      by_cases hS : S∈Fail
      · rw [indicator_of_notMem (show S∉Failᶜ from by simpa using hS)]
        exact bot_le
      · rw [indicator_of_mem (show S∈Failᶜ from hS)]
        have hSite (i : J) : S i∉B₁ := fun hi ↦ hS ⟨i,hi⟩
        simp [V,weight,ginibreFailureWeight,Set.piecewise,hSite]
    · have hh : 2*p ≤ W := by change 4*p ≤ W at hWidth; omega
      simpa only [Fintype.card_fin,rGood,ginibreWishartRadialMomentEnvelope,ν,mark] using
        lintegral_ginibreWishart_field_one_add_maxNorm_pow_le (I:=J) hk hkw p hh
  have hAll : (∫⁻ S, V S ∂ν) ≤ rBad+rGood := by
    have hV : Measurable V := by
      have hm : Measurable mark := ENNReal.measurable_ofReal.comp
        ((measurable_const.add measurable_ginibreMatrixField_norm).pow_const p)
      have hw : Measurable weight := Finset.measurable_prod _ (fun i _ ↦
        (measurable_ginibreFailureWeight hMeas a).comp (measurable_pi_apply i))
      exact hm.mul hw
    have hSplit (S : J → M) : V S = Fail.indicator V S+Failᶜ.indicator V S := by
      by_cases hS : S∈Fail <;> simp [hS]
    simp_rw [hSplit]
    rw [lintegral_add_left (hV.indicator hFail)]
    exact add_le_add hBad hGood
  have hCoreIdentity (Y : J → Haar) :
      ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i))) = core Y := by
    unfold core t
    rw [neg_mul]
  have hConst (Y : J → Haar) :
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α)*core Y*
        (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1) = c₀*core Y := by
    unfold c₀
    ac_rfl
  have hInner (Y : J → Haar) :
      (∫⁻ X : J → M, {X : J → M | T X∈Fail ∨ Y∈Outside}.indicator
        (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖) X ∂μ) ≤
      c₀*(rBad*core Y+rGood*Outside.indicator core Y) := by
    by_cases hY : Y∈Outside
    · have h := lintegral_ginibreRingRedistributed_weightedSite_le hL hk d u Q U B₀ hU hB z A Y
        he he₁ hz hδ heq hc.le hc' B₁ hInclude (fun _ ↦ 1) measurable_const
      have h' : (∫⁻ X : J → M, ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ∂μ) ≤
          c₀*core Y*(∫⁻ S, V S ∂ν) := by
        change (∫⁻ X : J → M, (1:ℝ≥0∞)*ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ∂μ) ≤
          (ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α)*
            ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i)))*
            (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1))*
            (∫⁻ S, (1:ℝ≥0∞)*mark S*weight S ∂ν) at h
        simpa only [one_mul,hCoreIdentity,hConst,V] using h
      have hLeft (X : J → M) : X∈{X : J → M | T X∈Fail ∨ Y∈Outside} := Or.inr hY
      simp_rw [indicator_of_mem (hLeft _),indicator_of_mem hY]
      refine h'.trans ((mul_le_mul' le_rfl hAll).trans_eq ?_)
      rw [mul_assoc,mul_add,mul_comm (core Y) rBad,mul_comm (core Y) rGood]
    · have h := lintegral_ginibreRingRedistributed_weightedSite_le hL hk d u Q U B₀ hU hB z A Y
        he he₁ hz hδ heq hc.le hc' B₁ hInclude fBad hfBad
      have hLhs (X : J → M) :
          {X : J → M | T X∈Fail ∨ Y∈Outside}.indicator
            (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖) X =
          fBad (T X)*ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ := by
        by_cases hX : T X∈Fail <;> simp [fBad,hX,hY]
      have hRhs (S : J → M) :
          fBad S*mark S*weight S = Fail.indicator V S := by
        by_cases hS : S∈Fail <;> simp [fBad,hS,V]
      simp_rw [hLhs]
      have h' : (∫⁻ X : J → M, fBad (T X)*ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ∂μ) ≤
          c₀*core Y*(∫⁻ S, Fail.indicator V S ∂ν) := by
        change (∫⁻ X : J → M, fBad (T X)*ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ∂μ) ≤
          (ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α)*
            ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i)))*
            (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1))*
            (∫⁻ S, fBad S*mark S*weight S ∂ν) at h
        rw [hCoreIdentity,hConst] at h
        simp_rw [hRhs] at h
        exact h
      rw [indicator_of_notMem hY,mul_zero,add_zero]
      refine h'.trans ((mul_le_mul' le_rfl hBad).trans_eq ?_)
      ac_rfl
  have hc₀ : c₀≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _))
  change (∫⁻ Y, (∫⁻ X : J → M, {X : J → M | T X∈Fail ∨ Y∈Outside}.indicator
    (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖) X ∂μ) ∂μH) ≤ _
  calc
    _ ≤ ∫⁻ Y, c₀*(rBad*core Y+rGood*Outside.indicator core Y) ∂μH := lintegral_mono hInner
    _ = c₀*(rBad*(∫⁻ Y, core Y ∂μH)+rGood*(∫⁻ Y, Outside.indicator core Y ∂μH)) := by
      have hA : Measurable (fun Y ↦ rBad*core Y) := measurable_const.mul hCore
      rw [lintegral_const_mul' _ _ hc₀,lintegral_add_left hA,
        lintegral_const_mul _ hCore,lintegral_const_mul _ (hCore.indicator hOutside)]
    _ ≤ _ := by
      have hBridge : (∫⁻ Y, core Y ∂μH) ≤ (ginibreHaarGaussianStepEnvelope k (2*t))^l :=
        lintegral_ginibreRingAngularPenalty_gaussian_le hk ht
      have hExit : (∫⁻ Y, Outside.indicator core Y ∂μH) ≤
          ENNReal.ofReal (Real.exp (-t*δAngle))*(ginibreHaarGaussianStepEnvelope k t)^l :=
        lintegral_ginibreRingAngularPenalty_outside_le hk ht
      refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hBridge) (mul_le_mul' le_rfl hExit))).trans_eq ?_
      simp only [c₀,rBad,rGood,mul_assoc]

/-- Before the frame and triangular source are integrated, the outside-chart
contribution has the exact aligned radial normalization and the Gaussian angular order. -/
theorem lintegral_ginibreRingRedistributed_outside_le (hL : 3 ≤ l+1) (hk : 0 < k) (hn : 0 < n)
    (d : Ambient ≃ Site (k+n) (l+1)) (u : ComplexUnitary Ambient)
    (Q : Matrix Amplitude F ℂ) (U : Matrix Amplitude P ℂ) (B₀ : J → M) (hU : Uᴴ*U=1)
    (hB : ∀ i, (B₀ i).PosDef ∧ B₀ i*B₀ i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B₀ i a b)
    (z : F → ℂ) (A : M)
    {e δ qMax c ε δAngle : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hc : 0 < c) (hc' : c ≤ ginibreRingRadialAngularRate k δ qMax)
    (hε : 0 < ε) (hε₁ : ε < 1) (hCone : (k:ℝ)*(4*ε) ≤ 1-(e^2+δ))
    (hPenalty : 2*(c*(n:ℝ)*(8*(k:ℝ)^2)) ≤ ginibreWishartTwoSidedRate ε*((k+n:ℕ):ℝ)/2)
    (hWidth : 4*(2*ginibreRingSpecialDimension k l) ≤ k+n) :
    let W := k+n
    let q := e^2
    let p := 2*ginibreRingSpecialDimension k l
    let t := c*(n:ℝ)
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    (∫⁻ Y : J → Haar,
      (∫⁻ X : J → M,
        {X : J → M | ginibreShiftedRadialField q X∈ginibreRadialFieldFailure (q+δ) ∨
            Y∈ginibreAngularFieldFailure δAngle}.indicator
          (fun X ↦ ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖) X
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) k k))
      ∂Measure.pi (fun _ : J ↦ complexUnitaryHaar F)) ≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
      (ginibreAlignedWishartMass (W:ℝ) q k n)^(l+1) *
      (ginibreWishartRadialFailureEnvelope k (l+1) W p ε*(ginibreHaarGaussianStepEnvelope k (2*t))^l +
        ginibreWishartRadialMomentEnvelope k (l+1) p*ENNReal.ofReal (Real.exp (-t*δAngle))*
          (ginibreHaarGaussianStepEnvelope k t)^l) := by
  apply lintegral_ginibreRingRedistributed_outsideSite_le hL hk hn d u Q U B₀ hU hB z A
    (δAngle:=δAngle) he he₁ hz hδ heq hc hc' hε hε₁ (ginibreWishartRadialFailure (e^2+δ))
    (measurableSet_ginibreWishartRadialFailure _) (fun _ _ hx ↦ hx) ?_ hPenalty hWidth
  exact measure_ginibreWishartRadialFailure_le (k+n) (Nat.add_pos_left hk n) hε hε₁ hCone

end NHBandPoisson
