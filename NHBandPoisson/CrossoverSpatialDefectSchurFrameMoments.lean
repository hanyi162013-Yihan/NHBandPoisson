module

public import NHBandPoisson.CrossoverPhysicalSpatialDefectStrictMass

/-! The frame factor in the spatial defect estimate has uniform
moments on the retained true tangent chart covered by the frame
moment theorem. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem measurable_crossoverSpatialDefectSchurFrameEnvelope (k l : ℕ) (τ K C : ℝ) :
    Measurable (crossoverSpatialDefectSchurFrameEnvelope (k := k) (l := l) · τ K C) := by
  have hj : Measurable (fun x : X[k,l] => (ginibreFrameTangentGreedyIntervalCount τ x:ℝ)) :=
    (measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_ginibreFrameTangentGreedyIntervalCount τ)
  have hE : Measurable (fun x : X[k,l] => ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)) :=
    measurable_ginibreFrameFieldEnergy.comp measurable_ginibreFrameClosedTangentField
  exact (measurable_ginibrePhysicalSchurFrameEnvelope k l).mul
    (((hj.const_add 1).const_mul K).add ((hE.const_add 1).const_mul C)).exp

theorem crossoverSpatialDefectSchurFrameEnvelope_nonneg {k l : ℕ}
    (x : X[k,l]) (τ K C : ℝ) : 0 ≤ crossoverSpatialDefectSchurFrameEnvelope x τ K C := by
  unfold crossoverSpatialDefectSchurFrameEnvelope ginibrePhysicalSchurFrameEnvelope
  positivity

set_option maxHeartbeats 4900000 in
theorem exists_lintegral_crossoverSpatialDefectSchurFrameEnvelope_pow_le (k : ℕ) :
    ∃ τ > 0, ∀ (p : ℕ) {K C : ℝ}, 0 ≤ K → 0 ≤ C →
      ∃ (W₀ : ℕ) (ε₀ η : ℝ) (M : ℝ≥0∞), 0 < ε₀ ∧ 0 < η ∧ M ≠ ⊤ ∧
      ∀ {l W : ℕ}, 3 ≤ l+1 → W₀ ≤ W → 0 < W → (l+1:ℝ)/W ≤ η →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (∫⁻ x : X[k,l] in ginibreFrameClippingBox ε,
        ENNReal.ofReal ((crossoverSpatialDefectSchurFrameEnvelope x τ K C)^p)
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤ M := by
  obtain ⟨τ,hτ,H⟩ := exists_ginibrePhysicalSchurFrameEnvelope_moments (δ := 1)
    (by norm_num) (by norm_num) k
  refine ⟨τ,hτ,?_⟩
  intro p K C hK hC
  obtain ⟨W₀,ε₀,η,M,hε₀,hη,hM,HM⟩ := H p
    (A := (p:ℝ)*K) (B := (p:ℝ)*C) (by positivity) (by positivity)
  let A₀ := Real.exp ((p:ℝ)*(K+C*(1+η)))
  refine ⟨W₀,ε₀,η,ENNReal.ofReal A₀*M,hε₀,hη,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM,?_⟩
  intro l W hL hW₀ hW hAspect ε hε hCut
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let F (x : X[k,l]) := ginibrePhysicalSchurFrameEnvelope x
  let j (x : X[k,l]) : ℝ := ginibreFrameTangentGreedyIntervalCount τ x
  let E (x : X[k,l]) := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let Q (x : X[k,l]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let g (x : X[k,l]) := ENNReal.ofReal
    ((F x)^p*Real.exp ((p:ℝ)*K*(j x)^2+(p:ℝ)*C*(W:ℝ)*Q x))
  have hQ := HM hL hW₀ hW hAspect (q := 0) (by norm_num) (by norm_num) hε hCut
  change (∫⁻ x in ginibreFrameClippingBox ε, g x ∂μ) ≤ M at hQ
  change _ ≤ ENNReal.ofReal A₀*M
  refine (lintegral_mono (μ := μ.restrict (ginibreFrameClippingBox ε))
    (g := fun x => ENNReal.ofReal A₀*g x) ?_).trans ?_
  · intro x
    have hF : 0 ≤ F x := by unfold F ginibrePhysicalSchurFrameEnvelope; positivity
    have hJ : j x ≤ (j x)^2 := by
      unfold j
      rw [pow_two]
      exact_mod_cast Nat.le_mul_self (ginibreFrameTangentGreedyIntervalCount τ x)
    have hEq : E x ≤ η+(W:ℝ)*Q x :=
      (ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x)
        (Nat.cast_pos.mpr hW)).trans (add_le_add hAspect le_rfl)
    change ENNReal.ofReal ((F x*Real.exp (K*(1+j x)+C*(1+E x)))^p) ≤
      ENNReal.ofReal A₀ * ENNReal.ofReal ((F x)^p*Real.exp ((p:ℝ)*K*(j x)^2+(p:ℝ)*C*(W:ℝ)*Q x))
    rw [mul_pow, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : (p:ℝ)*(K*(1+j x)+C*(1+E x)) ≤
        (p:ℝ)*(K+C*(1+η)) + (p:ℝ)*K*(j x)^2+(p:ℝ)*C*(W:ℝ)*Q x := by
      have h₁ := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (p:ℝ)*K by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hEq (show 0 ≤ (p:ℝ)*C by positivity)
      nlinarith only [h₁,h₂]
    change (F x)^p*Real.exp ((p:ℝ)*(K*(1+j x)+C*(1+E x))) ≤ _
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (pow_nonneg hF _)).trans_eq ?_
    rw [show (p:ℝ)*(K+C*(1+η))+(p:ℝ)*K*(j x)^2+(p:ℝ)*C*(W:ℝ)*Q x =
      (p:ℝ)*(K+C*(1+η))+((p:ℝ)*K*(j x)^2+(p:ℝ)*C*(W:ℝ)*Q x) by ring, Real.exp_add]
    ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hQ

end NHBandPoisson
