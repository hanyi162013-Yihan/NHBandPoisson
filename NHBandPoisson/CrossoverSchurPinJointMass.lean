module

public import NHBandPoisson.CrossoverSchurPinTrueMassLimit

/-! Joint tests for the unnormalized positive law of the physical frame
path and the complex Schur pin. The pinned path partition function
gives the limiting normalizer. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set Metric
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => (C(unitInterval,Fin 2→ℝ) × C(unitInterval,Fin 2→Fin 2→ℂ))
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem lintegral_crossoverSchurPinLimitDensity (Q : ProbabilityMeasure X) (z w : ℂ) :
    (∫⁻ v, crossoverSchurPinLimitDensity Q z w v) =
      ∫⁻ x, ENNReal.ofReal (crossoverSchurPinPathMass z w x) ∂(Q:Measure X) := by
  unfold crossoverSchurPinLimitDensity
  rw [lintegral_lintegral_swap (measurable_crossoverSchurPinLimitWeight z w).aemeasurable]
  exact lintegral_congr (fun x ↦ (ofReal_integral_eq_lintegral_ofReal
    (crossoverSchurPinHasSquare.regular (crossoverSchurPinHasSquare_continuum z w x)).2
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm)

theorem tendsto_lintegral_of_toReal_l1 {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f : ℕ → A → ℝ≥0∞) (g : A → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hf' : ∀ n x, f n x ≠ ⊤) (hg' : ∀ x, g x ≠ ⊤)
    (hI : (∫⁻ x, g x ∂μ) ≠ ⊤)
    (hD : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal |(f n x).toReal-(g x).toReal| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
  let d n x := ENNReal.ofReal |(f n x).toReal-(g x).toReal|
  have hb n x : f n x ≤ g x + d n x := by
    rw [← ENNReal.ofReal_toReal (hf' n x),← ENNReal.ofReal_toReal (hg' x)]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((f n x).toReal-(g x).toReal)])
  have hEventually : ∀ᶠ n in atTop, (∫⁻ x, f n x ∂μ) ≠ ⊤ := by
    filter_upwards [hD.eventually_lt_const (by norm_num : (0:ℝ≥0∞)<⊤)] with n hn
    exact (lt_of_le_of_lt ((lintegral_mono (hb n)).trans (lintegral_add_left hg _).le)
      (ENNReal.add_ne_top.mpr ⟨hI,hn.ne⟩).lt_top).ne
  have hGI := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hI
  have hDr := (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hD
  simp only [Function.comp_def,ENNReal.toReal_zero] at hDr
  have hr : Tendsto (fun n ↦ ∫ x, (f n x).toReal ∂μ) atTop (𝓝 (∫ x, (g x).toReal ∂μ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) _ hDr
    filter_upwards [hEventually] with n hn
    simpa only [edist_dist,Real.dist_eq] using dist_integral_le_lintegral_edist
      (integrable_toReal_of_lintegral_ne_top (hf n).aemeasurable hn) hGI
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  rw [integral_toReal hg.aemeasurable (ae_of_all _ fun x ↦ (hg' x).lt_top),
    ENNReal.ofReal_toReal hI] at h
  apply h.congr'
  filter_upwards [hEventually] with n hn
  exact (congrArg ENNReal.ofReal (integral_toReal (hf n).aemeasurable
    (ae_of_all _ fun x ↦ (hf' n x).lt_top))).trans (ENNReal.ofReal_toReal hn)

def crossoverSchurPinTrueTestDensity (l W : ℕ) (q : ℝ) (z w : ℂ) (φ : ℂ × X → ℝ) (v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (v,crossoverClosedTangentStatePath 2 l x)) *
    ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W !![z,v;0,w] x))
    ∂ginibreFrameNormalizedTrueTangentMeasure 1 l W q

def crossoverSchurPinLimitTestDensity (Q : ProbabilityMeasure X) (z w : ℂ) (φ : ℂ × X → ℝ) (v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (v,x)) * ENNReal.ofReal (Real.exp
    (-crossoverSourcePositiveContinuumCost !![z,v;0,w] x)) ∂(Q:Measure X)

theorem exists_tendsto_crossoverSchurPinJointMass
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n)
      (hFin n)).normalize).map (crossoverClosedTangentStatePath 2 (l n))) atTop (𝓝 Q) ∧
      ∀ (z w : ℂ) (φ : ℂ × X → ℝ), Continuous φ → (∀ p, 0 ≤ φ p) → (∀ p, φ p ≤ 1) →
        let f n := crossoverSchurPinTrueTestDensity (l n) (W n) (q n) z w φ
        let g := crossoverSchurPinLimitTestDensity Q z w φ
        Tendsto (fun n ↦ ∫⁻ v, ENNReal.ofReal |(f n v).toReal-(g v).toReal|) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫⁻ v, f n v) atTop (𝓝 (∫⁻ v, g v)) := by
  intro hFin
  obtain ⟨Q,hQ,hTest⟩ := exists_tendsto_lintegral_trueFrame_crossoverPositiveSource_test 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,?_⟩
  intro z w φ hφ h₀ h₁ f g
  let μ n := ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
  let _ (n : ℕ) : IsFiniteMeasure (μ n) :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hmf n : Measurable (f n) := by
    have hp : Measurable (fun p : ℂ × U[l n] ↦ φ (p.1,crossoverClosedTangentStatePath 2 (l n) p.2)) :=
      hφ.measurable.comp (measurable_fst.prodMk ((measurable_crossoverClosedTangentStatePath _ _).comp measurable_snd))
    exact (hp.ennreal_ofReal.mul (measurable_crossoverSchurPinFiniteWeight _ _ (hW n) z w)).lintegral_prod_right' (ν:=μ n)
  have hmg : Measurable g :=
    (hφ.measurable.ennreal_ofReal.mul (measurable_crossoverSchurPinLimitWeight z w)).lintegral_prod_right' (ν:=(Q:Measure X))
  have he p : ENNReal.ofReal (φ p) ≤ 1 := (ENNReal.ofReal_le_ofReal (h₁ p)).trans_eq ENNReal.ofReal_one
  have hf n v : f n v ≤ crossoverSchurPinTrueDensity (l n) (W n) (q n) z w v :=
    lintegral_mono (fun x ↦ (mul_le_mul' (he _) le_rfl).trans_eq (one_mul _))
  have hg v : g v ≤ crossoverSchurPinLimitDensity Q z w v :=
    lintegral_mono (fun x ↦ (mul_le_mul' (he _) le_rfl).trans_eq (one_mul _))
  have hb n v := (hf n v).trans (crossoverSchurPinTrueDensity_le_one _ _ _ z w v)
  have hpt v : Tendsto (fun n ↦ f n v) atTop (𝓝 (g v)) := by
    have h := hTest !![z,v;0,w] (fun x ↦ φ (v,x)) (hφ.comp (continuous_const.prodMk continuous_id))
      (fun x ↦ h₀ (v,x)) (fun x ↦ h₁ (v,x))
    simpa only [f,g,crossoverSchurPinTrueTestDensity,crossoverSchurPinLimitTestDensity,ENNReal.ofReal_mul (h₀ _)] using h
  have hL1 := tendsto_lintegral_abs_sub_of_closedBall_tight f g hmf hmg hb hpt (fun p hp ↦ by
    obtain ⟨R,hR⟩ := exists_eventually_crossoverSchurPinTrueDensity_tail_le q hq₀ hδ hδ' hq hBulk hQL l W
      hL hW hWide hτ hRatio hp
    exact ⟨R,hR.mono (fun n hn ↦ (lintegral_mono (hf n)).trans (hn z w))⟩)
  obtain ⟨hi,_,_⟩ := integrable_crossoverSchurPinPathMass_of_limit q hq₀ hδ hδ' hq hBulk hQL l W hL hW hWide
    hτ hRatio Q hQ z w
  have hI : (∫⁻ v, g v) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono hg)
    rw [lintegral_crossoverSchurPinLimitDensity,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ (crossoverSchurPinPathMass_pos _ _ x).le)]
    exact ENNReal.ofReal_ne_top
  exact ⟨hL1,tendsto_lintegral_of_toReal_l1 f g hmf hmg (fun n v ↦ ((hb n v).trans_lt ENNReal.one_lt_top).ne)
    (fun v ↦ ((le_of_tendsto (hpt v) (.of_forall fun n ↦ hb n v)).trans_lt ENNReal.one_lt_top).ne) hI hL1⟩

/-- The limiting normalizer is strictly positive, so normalization of the
joint law preserves convergence for every continuous test in [0,1]. -/
theorem exists_tendsto_normalized_crossoverSchurPinJointMass
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    ∃ Q : ProbabilityMeasure X, Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n)
      (hFin n)).normalize).map (crossoverClosedTangentStatePath 2 (l n))) atTop (𝓝 Q) ∧
      ∀ z w : ℂ,
        let Z n := ∫⁻ v, crossoverSchurPinTrueDensity (l n) (W n) (q n) z w v
        let A := ∫ x, crossoverSchurPinPathMass z w x ∂(Q:Measure X)
        0 < A ∧ A ≤ Real.pi*Real.exp (-(Complex.normSq z+Complex.normSq w)) ∧
        Tendsto Z atTop (𝓝 (ENNReal.ofReal A)) ∧
        (∀ᶠ n in atTop, Z n ≠ 0 ∧ Z n ≠ ⊤) ∧
        ∀ (φ : ℂ × X → ℝ), Continuous φ → (∀ p, 0 ≤ φ p) → (∀ p, φ p ≤ 1) →
          Tendsto (fun n ↦ (∫⁻ v, crossoverSchurPinTrueTestDensity (l n) (W n) (q n) z w φ v).toReal /
            (Z n).toReal) atTop (𝓝 ((∫⁻ v, crossoverSchurPinLimitTestDensity Q z w φ v).toReal / A)) := by
  intro hFin
  obtain ⟨Q,hQ,hT⟩ := exists_tendsto_crossoverSchurPinJointMass q hq₀ hδ hδ' hq hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,?_⟩
  intro z w Z A
  obtain ⟨hi,hp,hB⟩ := integrable_crossoverSchurPinPathMass_of_limit q hq₀ hδ hδ' hq hBulk hQL l W
    hL hW hWide hτ hRatio Q hQ z w
  have hm : (∫⁻ v, crossoverSchurPinLimitDensity Q z w v) = ENNReal.ofReal A := by
    rw [lintegral_crossoverSchurPinLimitDensity,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ (crossoverSchurPinPathMass_pos _ _ x).le)]
  have hZ : Tendsto Z atTop (𝓝 (ENNReal.ofReal A)) := by
    rw [← hm]
    simpa only [Z,crossoverSchurPinTrueDensity,crossoverSchurPinLimitDensity,crossoverSchurPinTrueTestDensity,
      crossoverSchurPinLimitTestDensity,ENNReal.ofReal_one,one_mul] using
      (hT z w (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)).2
  refine ⟨hp,hB,hZ,(hZ.eventually_ne (ENNReal.ofReal_pos.mpr hp).ne').and
    (hZ.eventually_ne ENNReal.ofReal_ne_top),?_⟩
  intro φ hφ h₀ h₁
  have hfin : (∫⁻ v, crossoverSchurPinLimitTestDensity Q z w φ v) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hm ▸ ENNReal.ofReal_ne_top)
    apply lintegral_mono
    intro v
    apply lintegral_mono
    intro x
    exact (mul_le_mul' ((ENNReal.ofReal_le_ofReal (h₁ _)).trans_eq ENNReal.ofReal_one) le_rfl).trans_eq (one_mul _)
  have hN := (ENNReal.continuousAt_toReal hfin).tendsto.comp (hT z w φ hφ h₀ h₁).2
  have hD := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hZ
  rw [ENNReal.toReal_ofReal hp.le] at hD
  exact hN.div hD hp.ne'

end NHBandPoisson
