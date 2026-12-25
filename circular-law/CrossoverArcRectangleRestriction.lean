module

public import CrossoverArcRestrictionMarkedBounds
public import NHBandPoisson.CrossoverArcEndpointTraceApproximation
public import NHBandPoisson.CrossoverArcRectangleTests

/-! Uniform expectation estimates for the cofactor trace with closed
rectangular spectral windows. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem exists_crossoverArcEndpointTrace_rectangleComparison_of_marked_bounds
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ D A B C : ℝ, 0≤D ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧
      ∀ {l k : ℕ} {E : Type*} [Fintype E]
        (U V : Finset (Site (1+k) (l+1))) (_hVU : V⊆U)
        (h : Fin (l+1)→ℂ) {K J₀ e : ℝ} (_hK : 0≤K) (_hJ : 2≤J₀) (_he : 0≤e)
        (_hh : ∀ i,‖h i‖≤K) (η g r : ℝ→ℂ) (b : E→ℝ→ℂ) (c : E→ℂ) (_hc : ∀ j,‖c j‖≤K),
        let x (i : Site (1+k) (l+1)) := quadraticRingSiteTime i.1
        let H (i : Site (1+k) (l+1)) := h i.1
        let ξ (i : Site (1+k) (l+1)) := η (x i)
        let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
        let f := (planarClosedRectangle a₁ a₂ b₁ b₂).indicator (fun _ ↦ (1:ℂ))
        (∀ i∉V,ξ i=0) →
        (∀ s i,crossoverArcRestrictionWeight U V s i=g (x i)-s*r (x i)) →
        (∀ z i,(H i-z)*crossoverArcRestrictionWeightSlope U V i=
          ∑ j,(z-c j)*b j (x i)) →
        (∀ p : Fin (l+1)→ℂ, (∀ i,‖p i‖≤(D+K)*(1+2*J₀)) →
          crossoverArcCenterMarkedBorderProduct k η g p≤1 ∧
          crossoverArcCenterMarkedBorderProduct k η r p≤ENNReal.ofReal e ∧
          ∀ j,crossoverArcCenterMarkedBorderProduct k η (b j) p≤ENNReal.ofReal e) →
        (∫⁻ X,‖crossoverArcEndpointTrace V X H ξ ε f-
          crossoverArcEndpointTrace U X H ξ ε f‖ₑ ∂matrixLaw (1+k) (l+1)) ≤
          ENNReal.ofReal (B*((Fintype.card E:ℝ)*(D+K)*e)*(14*Real.pi+4*Real.pi*Real.log J₀) +
            C*A*(1/J₀+2*e)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨D,A,B,hD,hA,hB,f,hf,hOutside,hfA,hfB,hlim⟩ :=
    exists_crossoverRectangleExteriorTests a₁ a₂ b₁ b₂ ha hb
  obtain ⟨C,hC,hComp⟩ := exists_crossoverArcRestrictionTrace_expectedComparison_of_marked_bounds
  refine ⟨D,A,B,C,hD,hA,hB,hC,?_⟩
  intro l k E _ U V hVU h K J₀ e hK hJ he hh η g r b c hc x H ξ ε F hξ hG hV hMom
  apply lintegral_enorm_crossoverArcEndpointTrace_sub_le_of_pointwise
    (matrixLaw (1+k) (l+1)) V U id (fun _ ↦ H) (fun _ ↦ H) ξ ξ ε
    measurable_id measurable_const measurable_const (fun n ↦ (hf n).continuous.measurable) hlim
  refine Filter.Eventually.of_forall (fun n ↦ ?_)
  have hn := hComp U V hVU h hK hD hJ he hh η g r b c hc (hf n) (hOutside n) hξ hG hV hMom
  simp only [crossoverArcRestrictionTrace_zero_eq_endpoint U V hVU,
    crossoverArcRestrictionTrace_one_eq_endpoint U V hVU] at hn
  refine (lintegral_mono (fun X ↦ ?_)).trans (hn.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [Real.pi_gt_three])
  · have hJ₀ : 0≤J₀ := by linarith
    have hLog : 0≤Real.log J₀ := Real.log_nonneg (by linarith)
    have hLog₂ : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hfB n) (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfA n) hC) (by positivity)) (by positivity))

end NHBandPoisson
