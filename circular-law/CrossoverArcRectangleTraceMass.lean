module

public import CrossoverArcRectangleRestriction

/-! A single endpoint trace on a closed rectangle is bounded by the
mixed ordinary-pin cofactor moment of its mark and its support. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

@[simp] theorem crossoverArcEndpointTrace_zero_mark {W L : ℕ}
    (U : Finset (Site W L)) (X : BandMatrix W L) (H : Site W L→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcEndpointTrace U X H 0 ε f=0 := by
  simpa only [Finset.sum_empty, Finset.univ_eq_empty, Pi.zero_def] using
    (crossoverArcEndpointTrace_sum_marks U X H (fun (_ : Empty) _ ↦ 0) ε f)

set_option linter.unusedVariables false in
theorem exists_crossoverArcEndpointTrace_rectangleMass_of_marked_bound
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ D A : ℝ, 0≤D ∧ 0≤A ∧ ∀ {l k : ℕ}
      (U : Finset (Site (1+k) (l+1))) (h : Fin (l+1)→ℂ) {K : ℝ} (hK : 0≤K)
      (hh : ∀ i,‖h i‖≤K) (η g : ℝ→ℂ) (hg : ∀ t,‖g t‖≤1)
      (hG : ∀ i : Site (1+k) (l+1),crossoverArcSiteIndicator U i=g (quadraticRingSiteTime i.1))
      (e : ℝ≥0∞) (he : e≠⊤)
      (hMom : ∀ p : Fin (l+1)→ℂ,(∀ i,‖p i‖≤D+K) →
        crossoverArcCenterMarkedBorderProduct k η g p≤e),
      let H (i : Site (1+k) (l+1)) := h i.1
      let ξ (i : Site (1+k) (l+1)) := η (quadraticRingSiteTime i.1)
      let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
      let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
      (∫⁻ X,‖crossoverArcEndpointTrace U X H ξ ε f‖ₑ ∂matrixLaw (1+k) (l+1)) ≤
        ENNReal.ofReal A*e := by
  obtain ⟨D,A,B,hD,hA,hB,f,hf,hOutside,hfA,hfB,hlim⟩ :=
    exists_crossoverRectangleExteriorTests a₁ a₂ b₁ b₂ ha hb
  refine ⟨D,A,hD,hA,?_⟩
  intro l k U h K hK hh η g hg hG e he hMom H ξ ε F
  let μ := matrixLaw (1+k) (l+1)
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by
    unfold crossoverArcIntervalMicroscopicScale
    positivity)
  suffices (∫⁻ X,‖crossoverArcEndpointTrace U X H ξ ε F-
      crossoverArcEndpointTrace U X H 0 ε F‖ₑ ∂μ)≤ENNReal.ofReal A*e by
    simpa only [crossoverArcEndpointTrace_zero_mark,sub_zero] using this
  apply lintegral_enorm_crossoverArcEndpointTrace_sub_le_of_pointwise μ U U id
    (fun _ ↦ H) (fun _ ↦ H) ξ 0 ε measurable_id measurable_const measurable_const
    (fun n ↦ (hf n).continuous.measurable) hlim
  refine Filter.Eventually.of_forall (fun n ↦ ?_)
  simp only [id_eq,crossoverArcEndpointTrace_zero_mark,sub_zero]
  let m := l+(l+1)*k
  let hm : (l+1)*(1+k)=m+1 := by unfold m; ring
  let hm' := Nat.add_comm 1 m
  let ω (z : ℂ) := ENNReal.ofReal ‖f n z‖
  let β (z : ℂ) (i : Fin (l+1)) := h i*g (quadraticRingSiteTime i)+z*(1-g (quadraticRingSiteTime i))
  have hOff : crossoverArcOrdinaryPinOffset U U H ξ ε 0 0=fun z i ↦ ε*β z i.1 := by
    funext z i
    simp only [crossoverArcOrdinaryPinOffset,crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl U),
      zero_mul,add_zero,hG,β,H]
  have hGr : (fun (_ : ℂ) (i : Site (1+k) (l+1)) ↦ crossoverArcRestrictionWeight U U 0 i) =
      fun _ i ↦ g (quadraticRingSiteTime i.1) := by
    funext z i
    rw [crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl U),hG]
  have hPin (z : ℂ) (hz : ω z≠0) (i : Fin (l+1)) : ‖z-β z i‖≤D+K := by
    have hzD : ‖z‖≤D := le_of_not_gt (fun hgt ↦ hz (by simp [ω,hOutside n z hgt]))
    unfold β
    rw [show ∀ z a G : ℂ,z-(a*G+z*(1-G))=(z-a)*G by intros; ring,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans
      ((norm_sub_le _ _).trans (add_le_add hzD (hh i)))
  have hMass := (lintegral_crossoverArcRestriction_moments_le_spatialBorders hm hm' U U
    (Finset.Subset.refl U) H ξ hε 0 0 (hf n)).1
  have hBound := crossoverArcSpatialBorderMomentEnvelope_le_of_marked_bounds (k:=k)
    η (fun (_ : Unit) ↦ g) β (fun _ _ ↦ 1) ω (fun _ ↦ 1) (fun _ ↦ e)
    (by simpa using he) (fun _ _ _ ↦ by simp) hPin (fun a ha _ ↦ hMom a ha)
  simp only [Fintype.sum_unique,one_mul] at hBound
  have hNorm : (∫⁻ X,‖crossoverArcEndpointTrace U X H ξ ε (f n)‖ₑ ∂μ) ≤
      ∫⁻ X,crossoverArcRestrictionTraceAbsoluteRootSum U U X H ξ ε 0 0 (f n) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_crossoverArcRestrictionPencilPolynomial_separable (by omega : 0<1+k)
      U U (Finset.Subset.refl U) H ξ hε 0 0] with X hSep
    rw [← ofReal_norm]
    exact ofReal_norm_crossoverArcRestrictionTrace_le_absoluteRootSum U U X H ξ ε 0 0 (f n) hSep
  have hCmp := hNorm.trans (hMass.trans (crossoverArcSpatialBorderProductIntegral_le_envelope _ _ _ _ _ _ _))
  rw [hOff,hGr] at hCmp
  have hfc : HasCompactSupport (f n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) D)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun ht ↦ hz (hOutside n z ht)
  have hω : (∫⁻ z : ℂ,ω z)≤ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((hf n).continuous.integrable_of_hasCompactSupport hfc).norm)
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfA n)
  exact hCmp.trans (hBound.trans (mul_le_mul' hω le_rfl))

end NHBandPoisson
