module

public import NHBandPoisson.CrossoverSchurPinBulkDensityBound

/-! Full-plane joint convergence of the physical positive frame and its unnormalized Schur pin at every interior bulk center. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set Metric
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => (C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ))
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem exists_tendsto_crossoverSchurPinBulkJointMass
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (sq_nonneg _) (hBulk n)
      (by exact_mod_cast hW n : 0<(W n:ℝ))
    let P n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath 2 (l n)
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ (P n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ (z : ℂ) (φ : ℂ × X → ℝ), Continuous φ → (∀ p, 0≤φ p) → (∀ p, φ p≤1) →
        let f n := crossoverSchurPinBulkTrueTestDensity (l n) (W n) (a n) z φ
        let g := crossoverSchurPinLimitTestDensity Q z (-z) φ
        Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(f n v).toReal-(g v).toReal|) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫⁻ v, f n v) atTop (𝓝 (∫⁻ v, g v)) := by
  intro q hFin P Y
  obtain ⟨Q,hQ,hT⟩ := exists_tendsto_crossoverSchurPinBulkTrueTestDensity a hq₀ hδ hδ' hBulk hQL
    l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,?_⟩
  intro z φ hφ h₀ h₁ f g
  have hf n : Measurable (f n) := measurable_crossoverSchurPinBulkTrueTestDensity _ _ _ _ _ hφ.measurable
  have hg : Measurable g :=
    (hφ.measurable.ennreal_ofReal.mul (measurable_crossoverSchurPinLimitWeight z (-z))).lintegral_prod_right' (ν:=(Q:Measure X))
  have he x : ENNReal.ofReal (φ x)≤1 := (ENNReal.ofReal_le_ofReal (h₁ x)).trans_eq ENNReal.ofReal_one
  have hdom n v : f n v ≤ crossoverSchurPinBulkTrueDensity (l n) (W n) (a n) z v :=
    lintegral_mono (fun x ↦ (mul_le_mul' (he _) le_rfl).trans_eq (one_mul _))
  have hlim v : g v ≤ crossoverSchurPinLimitDensity Q z (-z) v :=
    lintegral_mono (fun x ↦ (mul_le_mul' (he _) le_rfl).trans_eq (one_mul _))
  have ht v : Tendsto (fun n ↦ f n v) atTop (𝓝 (g v)) := hT z v φ hφ h₀ h₁
  obtain ⟨K,hK,hB⟩ := exists_eventually_crossoverSchurPinBulkTrueDensity_le a hq₀ hδ hδ' hBulk hQL l W hL hW hWide hτ hRatio z
  have hL1 := tendsto_lintegral_abs_sub_of_closedBall_tight_eventually f g hf hg hK
    (hB.mono (fun n hn v ↦ (hdom n v).trans (hn v))) ht (fun p hp ↦ by
      obtain ⟨R,hR⟩ := exists_eventually_crossoverSchurPinBulkTrueDensity_tail_le a hq₀ hδ hδ' hBulk hQL l W hL hW
        hWide hτ hRatio z hp
      exact ⟨R,hR.mono (fun n hn ↦ (lintegral_mono (hdom n)).trans hn)⟩)
  obtain ⟨hi,_,_⟩ := integrable_crossoverSchurPinPathMass_of_limit q hq₀ hδ hδ' (fun _ ↦ sq_nonneg _)
    hBulk hQL l W hL hW hWide hτ hRatio Q hQ z (-z)
  have hI : (∫⁻ v, g v) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono hlim)
    rw [lintegral_crossoverSchurPinLimitDensity,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ (crossoverSchurPinPathMass_pos _ _ x).le)]
    exact ENNReal.ofReal_ne_top
  exact ⟨hL1,tendsto_lintegral_of_toReal_l1 f g hf hg (fun n v ↦
    ne_top_of_le_ne_top (crossoverSchurPinBulkTrueDensity_ne_top _ _ _ _ v) (hdom n v))
    (fun v ↦ ne_top_of_le_ne_top hK (le_of_tendsto (ht v) (hB.mono (fun n hn ↦ (hdom n v).trans (hn v))))) hI hL1⟩

theorem exists_tendsto_normalized_crossoverSchurPinBulkJointMass
    (a : ℕ → ℂ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hδ : 0<δ) (hδ' : δ≤1)
    (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0<W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (sq_nonneg _) (hBulk n)
      (by exact_mod_cast hW n : 0<(W n:ℝ))
    let P n := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath 2 (l n)
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ (P n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ z : ℂ,
        let Z n := ∫⁻ v, crossoverSchurPinBulkTrueDensity (l n) (W n) (a n) z v
        let A := ∫ x, crossoverSchurPinPathMass z (-z) x ∂(Q:Measure X)
        0 < A ∧ A ≤ Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq (-z))) ∧
        Tendsto Z atTop (𝓝 (ENNReal.ofReal A)) ∧
        (∀ᶠ n in atTop, Z n ≠ 0 ∧ Z n ≠ ⊤) ∧
        ∀ (φ : ℂ × X → ℝ), Continuous φ → (∀ p, 0 ≤ φ p) → (∀ p, φ p ≤ 1) →
          Tendsto (fun n ↦ (∫⁻ v, crossoverSchurPinBulkTrueTestDensity (l n) (W n) (a n) z φ v).toReal /
            (Z n).toReal) atTop (𝓝 ((∫⁻ v, crossoverSchurPinLimitTestDensity Q z (-z) φ v).toReal / A)) := by
  intro q hFin P Y
  obtain ⟨Q,hQ,hT⟩ := exists_tendsto_crossoverSchurPinBulkJointMass a hq₀ hδ hδ' hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,?_⟩
  intro z Z A
  obtain ⟨hi,hp,hB⟩ := integrable_crossoverSchurPinPathMass_of_limit q hq₀ hδ hδ' (fun _ ↦ sq_nonneg _) hBulk hQL l W
    hL hW hWide hτ hRatio Q hQ z (-z)
  have hm : (∫⁻ v, crossoverSchurPinLimitDensity Q z (-z) v) = ENNReal.ofReal A := by
    rw [lintegral_crossoverSchurPinLimitDensity,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ (crossoverSchurPinPathMass_pos _ _ x).le)]
  have hZ : Tendsto Z atTop (𝓝 (ENNReal.ofReal A)) := by
    rw [← hm]
    simpa only [Z,crossoverSchurPinBulkTrueDensity,crossoverSchurPinLimitDensity,crossoverSchurPinBulkTrueTestDensity,
      crossoverSchurPinLimitTestDensity,ENNReal.ofReal_one,one_mul] using
      (hT z (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)).2
  refine ⟨hp,hB,hZ,(hZ.eventually_ne (ENNReal.ofReal_pos.mpr hp).ne').and
    (hZ.eventually_ne ENNReal.ofReal_ne_top),?_⟩
  intro φ hφ h₀ h₁
  have hfin : (∫⁻ v, crossoverSchurPinLimitTestDensity Q z (-z) φ v) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hm ▸ ENNReal.ofReal_ne_top)
    apply lintegral_mono
    intro v
    apply lintegral_mono
    intro x
    exact (mul_le_mul' ((ENNReal.ofReal_le_ofReal (h₁ _)).trans_eq ENNReal.ofReal_one) le_rfl).trans_eq (one_mul _)
  have hN := (ENNReal.continuousAt_toReal hfin).tendsto.comp (hT z φ hφ h₀ h₁).2
  have hD := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hZ
  rw [ENNReal.toReal_ofReal hp.le] at hD
  exact hN.div hD hp.ne'

end NHBandPoisson
