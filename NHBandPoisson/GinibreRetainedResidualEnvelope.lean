module

public import NHBandPoisson.GinibrePhysicalFrameEnvelopeMoments
public import NHBandPoisson.GinibreRetainedExtensiveMoment

/-! The product of the frame, extensive determinant, and exponential
weights left by the triangular integration has a bounded moment on
the retained reference chart. The greedy threshold precedes all
fixed exponential coefficients. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R[" k "," l "]" => (Fin (l+1) → M[k])
local notation "U[" k "," l "]" => (Fin (l+1) → G[k])

set_option maxHeartbeats 11000000 in
theorem exists_lintegral_ginibreRetainedResidualEnvelope_moment
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ τ₀ d : ℝ, 0<τ₀ ∧ 0<d ∧ ∀ {A₀ B₀ Aτ D B R₀ : ℝ},
      0≤A₀ → 0≤B₀ → 0<Aτ → 0<D → 0≤B → 0≤R₀ →
      ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C₀ : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
      ∀ {q ε τ : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → 0<τ → (l+1:ℝ)/W≤η →
      (l+1:ℝ)*τ≤Aτ*((l+1:ℝ)/W) →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ z : Fin (k+1) → ℂ, (∀ i, ‖z i‖≤1) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤d → (∀ i, ‖z i-a‖≤ρ) →
      (l+1:ℝ)*ρ≤R₀*Real.sqrt ((l+1:ℝ)/W) →
      ∀ {b : ℝ}, 0<b → ∀ v : U[k,l] → ℝ, Measurable v →
      ∀ ξ : U[k,l] → R[k,l], Measurable ξ → ∀ hξ : ∀ y i, (ξ y i).IsHermitian,
      (∀ y i, ginibreMatrixOperatorNorm (ξ y i)≤d) →
      (∀ y, (∑ i, (ginibreMatrixOperatorNorm (ξ y i))^2)≤D*ginibreTotalStepEnergy y) →
      let γ (y : U[k,l]) (i : Fin (l+1)) := ginibreHermitianExponential (ξ y i) (hξ y i)
      let ω := ginibreSpectralHeatBridge (k+1) τ l
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      (∫⁻ y, (w y)^2 ∂ω)≤ENNReal.ofReal B →
      (∀ᵐ y ∂ω.restrict {y | ∀ i, ginibreAngularStepEnergy (y i)<b}, ginibreOrderedFinProduct (γ y)=1) →
      let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
      let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
        (ginibreScalarWishartTube d)
      let m := μ.prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[k,l]×R[k,l]×U[k,l] → G[k],
      let Y (x : X[k,l]×R[k,l]×U[k,l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      let E₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let E₁ (x : X[k,l]×R[k,l]×U[k,l]) :=
        ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x.1) (ginibrePhysicalFrameForward x.1)
          (fun i ↦ x.2.1 i-ginibreRingRadialShift z (Y x) i) (Y x) a
      (∫⁻ x, ENNReal.ofReal
        ((ginibrePhysicalSchurFrameEnvelope x.1*‖(E₁ x).det/E₀.det‖)^p*
          Real.exp (A₀*(ginibreFrameTangentGreedyIntervalCount τ₀ x.1:ℝ)^2+
            B₀*(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x.1))) ∂m)≤C₀ := by
  obtain ⟨τ₀,hτ₀,HFrame⟩ := exists_ginibrePhysicalSchurFrameEnvelope_moments hδ hδ' k
  obtain ⟨d,hd,HExt⟩ := exists_ginibreRetainedExtensive_envelope hδ hδ' k (2*p)
  refine ⟨τ₀,d,hτ₀,hd,?_⟩
  intro A₀ B₀ Aτ D B R₀ hA₀ hB₀ haτ hD hB hR₀
  obtain ⟨W₁,ε₁,η₁,C₁,hε₁,hη₁,hC₁,H₁⟩ := HFrame (2*p)
    (show 0≤2*A₀ by positivity) (show 0≤2*B₀ by positivity)
  obtain ⟨W₂,ε₂,η₂,C₂,hε₂,hη₂,hC₂,H₂⟩ := HExt haτ hD hB hR₀
  let M₀ := (ENNReal.ofReal B)^(1/2:ℝ)
  let C₀ := (M₀*C₁)^(1/2:ℝ)*C₂^(1/2:ℝ)
  have hM₀ : M₀≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hC₀ : C₀≠⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hM₀ hC₁))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₂)
  refine ⟨max W₁ W₂,min ε₁ ε₂,min η₁ η₂,C₀,lt_min hε₁ hε₂,lt_min hη₁ hη₂,hC₀,?_⟩
  intro l W hL hW₀ hW q ε τ hq hBulk hε hCut hτ hh hτh a ha z hz ρ hρ hρd hOff hρs b hb v hv ξ hξ
    hHerm hAng hAngular γ ω w hw₂ hClosed μ ν m a₀ Y E₀ E₁
  let Ω := X[k,l]×R[k,l]×U[k,l]
  let Q (x : X[k,l]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let j (x : X[k,l]) := (ginibreFrameTangentGreedyIntervalCount τ₀ x:ℝ)
  let e (x : X[k,l]) := A₀*(j x)^2+B₀*(W:ℝ)*Q x
  let f (x : X[k,l]) := ENNReal.ofReal ((ginibrePhysicalSchurFrameEnvelope x)^p*Real.exp (e x))
  have hQ : Measurable Q := measurable_ginibreFrameFieldQuartic.comp measurable_ginibreFrameClosedTangentField
  have hj : Measurable j := (measurable_of_countable (fun j : ℕ ↦ (j:ℝ))).comp
    (measurable_ginibreFrameTangentGreedyIntervalCount τ₀)
  have he : Measurable e := ((hj.pow_const _).const_mul A₀).add (hQ.const_mul _)
  have hf : Measurable f := (((measurable_ginibrePhysicalSchurFrameEnvelope k l).pow_const _).mul
    (Real.continuous_exp.measurable.comp he)).ennreal_ofReal
  have hFrame : (∫⁻ x, f x^2 ∂μ)≤C₁ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le
      (H₁ hL ((le_max_left _ _).trans hW₀) hW (hh.trans (min_le_left _ _))
        hq hBulk hε (hCut.trans (min_le_left _ _)))
    unfold f e j Q
    rw [← ENNReal.ofReal_pow (by unfold ginibrePhysicalSchurFrameEnvelope; positivity),
      mul_pow,← pow_mul,mul_comm p 2,← Real.exp_nat_mul]
    push_cast
    ring_nf
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) hτ l
  have hν : ν Set.univ≤1 := by change (Measure.restrict _ _) Set.univ≤_; rw [Measure.restrict_apply_univ]; exact prob_le_one
  let _ : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hω : ω Set.univ≤1 := by simp
  have hw : Measurable w := measurable_ginibreAngularAbsoluteLikelihood _ _
    (continuous_ginibreAngularHeatCutoff b).measurable hv
  have hF : (∫⁻ x : Ω, f x.1^2 ∂m)≤M₀*C₁ := by
    have h := lintegral_fst_ginibreScalarReference_le μ ν ω hν hω w hw ENNReal.ofReal_ne_top hw₂
      (fun x ↦ f x^2) (hf.pow_const _)
    exact h.trans (mul_le_mul' le_rfl hFrame)
  obtain ⟨g,hg,hg₀,hgDom,hgM⟩ := H₂ hL ((le_max_right _ _).trans hW₀) hW hq hBulk hε
    (hCut.trans (min_le_right _ _)) hτ (hh.trans (min_le_right _ _)) hτh a ha z hz hρ hρd hOff hρs hb
    v hv ξ hξ hHerm hAng hAngular hw₂ hClosed a₀
  let g₀ (x : Ω) := ENNReal.ofReal ((g x)^p)
  have hg₀m : Measurable g₀ := (hg.pow_const _).ennreal_ofReal
  have hG : (∫⁻ x, g₀ x^2 ∂m)≤C₂ := by
    refine (lintegral_congr (fun x ↦ ?_)).trans_le hgM
    change (ENNReal.ofReal (g x^p))^2=ENNReal.ofReal (g x^(2*p))
    rw [← ENNReal.ofReal_pow (pow_nonneg (hg₀ x) p),← pow_mul,mul_comm p 2]
  have hDom : ∀ᵐ x : Ω ∂m, ENNReal.ofReal
      ((ginibrePhysicalSchurFrameEnvelope x.1*‖(E₁ x).det/E₀.det‖)^p*Real.exp (e x.1))≤f x.1*g₀ x := by
    filter_upwards [hgDom] with x hx
    have hNonneg : 0≤ginibrePhysicalSchurFrameEnvelope x.1 := by unfold ginibrePhysicalSchurFrameEnvelope; positivity
    rw [show (ginibrePhysicalSchurFrameEnvelope x.1*‖(E₁ x).det/E₀.det‖)^p*Real.exp (e x.1)=
        ((ginibrePhysicalSchurFrameEnvelope x.1)^p*Real.exp (e x.1))*‖(E₁ x).det/E₀.det‖^p by
      rw [mul_pow]; ring,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hNonneg _) (Real.exp_nonneg _))]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx p))
  have hCS : (∫⁻ x : Ω, f x.1*g₀ x ∂m)≤
      (∫⁻ x : Ω, f x.1^2 ∂m)^(1/2:ℝ)*(∫⁻ x, g₀ x^2 ∂m)^(1/2:ℝ) := by
    have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
    simpa only [Function.comp_apply,Pi.mul_apply,← one_div,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq m hc (hf.comp measurable_fst).aemeasurable hg₀m.aemeasurable
  exact (lintegral_mono_ae hDom).trans (hCS.trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hF (by norm_num)) (ENNReal.rpow_le_rpow hG (by norm_num))))

end NHBandPoisson
