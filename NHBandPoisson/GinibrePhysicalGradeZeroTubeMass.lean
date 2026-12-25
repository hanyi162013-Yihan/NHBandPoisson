module

public import NHBandPoisson.GinibreFramePhysicalJacobianMoments
public import NHBandPoisson.GinibreFrameNormalizedQuartic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The retained frame mass outside the near-flat Gaussian tube is
small in the wide-band regime. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_ginibrePhysicalGradeZeroTube_compl_mass_le {δ t u : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (ht : 0<t) (hu : 0<u) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
        μ {x | t<ginibreFrameActualPrefixDeviation x ∨
          u<(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)}≤
          C*ENNReal.ofReal ((l+1:ℝ)/W) := by
  obtain ⟨W₁,ε₁,η₁,C₁,hε₁,hη₁,hC₁,H₁⟩ :=
    exists_ginibreFrameRetained_prefixDeviation_moment hδ hδ' k 2
  obtain ⟨W₂,η₂,ε₂,C₂,hη₂,hε₂,_,H₂⟩ :=
    exists_lintegral_ginibreFrameNormalizedClosedQuartic_scaled_pow_le hδ hδ' k 0
  let C := C₁/ENNReal.ofReal (t^2)+ENNReal.ofReal C₂/ENNReal.ofReal u
  have ht₀ : ENNReal.ofReal (t^2)≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hu₀ : ENNReal.ofReal u≠0 := (ENNReal.ofReal_pos.mpr hu).ne'
  have hC : C≠⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.div_ne_top hC₁ ht₀,ENNReal.div_ne_top ENNReal.ofReal_ne_top hu₀⟩
  refine ⟨max W₁ W₂,min ε₁ ε₂,min η₁ η₂,C,lt_min hε₁ hε₂,lt_min hη₁ hη₂,hC,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hAspect μ
  let X := GinibreHermitianComponent (k+1) → RingIncrements (l+1)
  let f (x : X) := ENNReal.ofReal ((ginibreFrameActualPrefixDeviation x)^2)
  let g (x : X) := ENNReal.ofReal ((W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))
  have hf : Measurable f := (measurable_ginibreFrameActualPrefixDeviation.pow_const _).ennreal_ofReal
  have hg : Measurable g := ((measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul _).ennreal_ofReal
  have hF := H₁ hL ((le_max_left _ _).trans hW₀) hW hq hBulk hε
    (hCut.trans (min_le_left _ _)) (hAspect.trans (min_le_left _ _))
  rw [Real.sq_sqrt (by positivity)] at hF
  have hG := H₂ hL ((le_max_right _ _).trans hW₀) hW (hAspect.trans (min_le_right _ _))
    hq hBulk hε (hCut.trans (min_le_right _ _))
  simp only [zero_add,pow_one] at hG
  let S : Set X := {x | ENNReal.ofReal (t^2)≤f x}
  let T : Set X := {x | ENNReal.ofReal u≤g x}
  have hSub : {x | t<ginibreFrameActualPrefixDeviation x ∨
      u<(W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)}⊆S∪T := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hx.le _))
    · exact Or.inr (ENNReal.ofReal_le_ofReal hx.le)
  have h₁ : μ S≤(C₁*ENNReal.ofReal ((l+1:ℝ)/W))/ENNReal.ofReal (t^2) :=
    (meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable ht₀ ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hF _)
  have h₂ : μ T≤(ENNReal.ofReal C₂*ENNReal.ofReal ((l+1:ℝ)/W))/ENNReal.ofReal u := by
    refine (meas_ge_le_lintegral_div (μ:=μ) hg.aemeasurable hu₀ ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _)
    rw [← ENNReal.ofReal_mul (by positivity : 0≤C₂)]
    exact hG
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_))
  unfold C
  rw [add_mul]
  simp only [ENNReal.div_eq_inv_mul]
  ac_rfl

end NHBandPoisson
