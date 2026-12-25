module

public import NHBandPoisson.CrossoverSpatialDefectSchurFrameMoments
public import NHBandPoisson.CrossoverCriticalFrameEnvelopeMoments

/-! Linear greedy-count moments control the retained physical spatial
defect envelope at bounded aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 4900000 in
theorem exists_lintegral_crossoverSpatialDefectSchurFrameEnvelope_pow_le_of_ratio_le
    (k : ℕ) {H : ℝ} (hH : 0 ≤ H) {m : ℝ≥0∞} (hm : m ≠ 0) :
    ∃ τ > 0, ∀ (p : ℕ) {K C : ℝ}, 0 ≤ K → 0 ≤ C →
      ∃ (ε₀ : ℝ) (M : ℝ≥0∞), 0 < ε₀ ∧ M ≠ ⊤ ∧
      ∀ {l W : ℕ}, 3 ≤ l+1 → 0 < W → (l+1:ℝ)/W ≤ H →
      m ≤ ginibreFrameTrueTangentMeasure k l W 0 Set.univ →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (∫⁻ x : X[k,l] in ginibreFrameClippingBox ε,
        ENNReal.ofReal ((crossoverSpatialDefectSchurFrameEnvelope x τ K C)^p)
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0) ≤ M := by
  obtain ⟨τ,hτ,Hframe⟩ := exists_lintegral_ginibrePhysicalSchurFrameEnvelope_le_of_ratio_le (δ := 1)
    (by norm_num) (by norm_num) hH k hm
  refine ⟨τ,hτ,?_⟩
  intro p K C hK hC
  obtain ⟨ε₀,M,hε₀,hM,HM⟩ := Hframe p
    (A := (p:ℝ)*K) (B := (p:ℝ)*C) (by positivity) (by positivity)
  let A₀ := Real.exp ((p:ℝ)*(K+C*(1+H)))
  refine ⟨ε₀,ENNReal.ofReal A₀*M,hε₀,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM,?_⟩
  intro l W hL hW hAspect hMass ε hε hCut
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let F (x : X[k,l]) := ginibrePhysicalSchurFrameEnvelope x
  let j (x : X[k,l]) : ℝ := ginibreFrameTangentGreedyIntervalCount τ x
  let E (x : X[k,l]) := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let Q (x : X[k,l]) := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  let g (x : X[k,l]) := ENNReal.ofReal
    ((F x)^p*Real.exp ((p:ℝ)*K*j x+(p:ℝ)*C*(W:ℝ)*Q x))
  have hQ := HM hL hW (q := 0) (by norm_num) (by norm_num) hε hCut hAspect hMass
  change (∫⁻ x in ginibreFrameClippingBox ε, g x ∂μ) ≤ M at hQ
  change _ ≤ ENNReal.ofReal A₀*M
  refine (lintegral_mono (μ := μ.restrict (ginibreFrameClippingBox ε))
    (g := fun x => ENNReal.ofReal A₀*g x) ?_).trans ?_
  · intro x
    have hF : 0 ≤ F x := by unfold F ginibrePhysicalSchurFrameEnvelope; positivity
    have hEq : E x ≤ H+(W:ℝ)*Q x :=
      (ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x)
        (Nat.cast_pos.mpr hW)).trans (add_le_add hAspect le_rfl)
    change ENNReal.ofReal ((F x*Real.exp (K*(1+j x)+C*(1+E x)))^p) ≤
      ENNReal.ofReal A₀ * ENNReal.ofReal ((F x)^p*Real.exp ((p:ℝ)*K*j x+(p:ℝ)*C*(W:ℝ)*Q x))
    rw [mul_pow, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : (p:ℝ)*(K*(1+j x)+C*(1+E x)) ≤
        (p:ℝ)*(K+C*(1+H)) + (p:ℝ)*K*j x+(p:ℝ)*C*(W:ℝ)*Q x := by
      have h₂ := mul_le_mul_of_nonneg_left hEq (show 0 ≤ (p:ℝ)*C by positivity)
      nlinarith only [h₂]
    change (F x)^p*Real.exp ((p:ℝ)*(K*(1+j x)+C*(1+E x))) ≤ _
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (pow_nonneg hF _)).trans_eq ?_
    rw [show (p:ℝ)*(K+C*(1+H))+(p:ℝ)*K*j x+(p:ℝ)*C*(W:ℝ)*Q x =
      (p:ℝ)*(K+C*(1+H))+((p:ℝ)*K*j x+(p:ℝ)*C*(W:ℝ)*Q x) by ring, Real.exp_add]
    ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hQ

end NHBandPoisson
