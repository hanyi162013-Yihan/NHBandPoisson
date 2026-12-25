module

public import NHBandPoisson.GinibreLocalSpecialCoefficients

/-! The local coefficient tolerances depend only on the internal
dimension and the prescribed error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ

private theorem ginibre_exists_near_pair {E : Type*} [NormedAddCommGroup E]
    (f : M × M → E) (hf : ContinuousAt f (1,1)) {s : ℝ} (hs : 0<s) :
    ∃ d : ℝ, 0<d ∧ ∀ g h : M, ‖g-1‖≤d → ‖h-1‖≤d → ‖f (g,h)-f (1,1)‖≤s := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hf s hs
  refine ⟨δ/2,by positivity,?_⟩
  intro g h₁ hg hh
  have hv : ‖(g,h₁)-(1,1)‖≤δ/2 := norm_prod_le_iff.mpr ⟨hg,hh⟩
  have hv' : dist (g,h₁) (1,1)<δ := by
    rw [dist_eq_norm]
    exact hv.trans_lt (by linarith)
  have hF := h hv'
  rw [dist_eq_norm] at hF
  exact hF.le

theorem exists_ginibreLocalSpecialCoefficients_near {s : ℝ} (hs : 0<s) :
    ∃ d : ℝ, 0<d ∧ ∀ g h : M, ‖g-1‖≤d → ‖h-1‖≤d →
      ‖ginibreLocalSpecialThetaLeft g h-ginibreLocalSpecialThetaLeft (1:M) 1‖≤s ∧
      ‖ginibreLocalSpecialThetaRight g h-ginibreLocalSpecialThetaRight (1:M) 1‖≤s ∧
      ‖ginibreLocalSpecialEdgeCovariance g h-ginibreLocalSpecialEdgeCovariance (1:M) 1‖≤s := by
  obtain ⟨d₁,h₁,hLeft⟩ := ginibre_exists_near_pair _ (continuousAt_ginibreLocalSpecialThetaLeft (F:=F)) hs
  obtain ⟨d₂,h₂,hRight⟩ := ginibre_exists_near_pair _ (continuousAt_ginibreLocalSpecialThetaRight (F:=F)) hs
  obtain ⟨d₃,h₃,hCov⟩ := ginibre_exists_near_pair _ (continuousAt_ginibreLocalSpecialEdgeCovariance (F:=F)) hs
  refine ⟨min d₁ (min d₂ d₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro g h hg hh
  have h₁' : min d₁ (min d₂ d₃)≤d₁ := min_le_left _ _
  have h₂' : min d₁ (min d₂ d₃)≤d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃' : min d₁ (min d₂ d₃)≤d₃ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hLeft g h (hg.trans h₁') (hh.trans h₁'),hRight g h (hg.trans h₂') (hh.trans h₂'),
    hCov g h (hg.trans h₃') (hh.trans h₃')⟩

end NHBandPoisson
