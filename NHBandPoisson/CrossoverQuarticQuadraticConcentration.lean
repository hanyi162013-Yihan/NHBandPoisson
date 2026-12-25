module

public import NHBandPoisson.CrossoverQuarticUnrestrictedConcentration
public import NHBandPoisson.CrossoverQuarticFrameCouplingLimit
public import NHBandPoisson.CrossoverQuadraticReadoutProbabilityTransfer

/-! The actual closed-frame quartic sum concentrates around the
unrestricted Gaussian mean under the normalized quadratic reference. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates (k + 1)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

private theorem tendsto_measure_event_lt_of_integral_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (f : ∀ n, Ω n → ℝ) (hf : ∀ n, Measurable (f n)) (hf₀ : ∀ n x, 0 ≤ f n x)
    (hI : ∀ᶠ n in atTop, Integrable (f n) (μ n))
    (hMean : Tendsto (fun n ↦ ∫ x, f n x ∂μ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {x | ε < f n x}) atTop (𝓝 0) := by
  let a := ENNReal.ofReal ε
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have ht : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr ha
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, f n x ∂μ n) * a⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, f n x ∂μ n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hMean
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := a⁻¹) h (Or.inr ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hI] with n hn
  have hSub : {x | ε < f n x} ⊆ {x | a ≤ ENNReal.ofReal (f n x)} :=
    fun x hx ↦ ENNReal.ofReal_le_ofReal (le_of_lt hx)
  calc
    _ ≤ μ n {x | a ≤ ENNReal.ofReal (f n x)} := measure_mono hSub
    _ ≤ (∫⁻ x, ENNReal.ofReal (f n x) ∂μ n) / a :=
      meas_ge_le_lintegral_div (hf n).ennreal_ofReal.aemeasurable ha ENNReal.ofReal_ne_top
    _ = _ := by
      rw [div_eq_mul_inv, ← ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ (hf₀ n))]

set_option maxHeartbeats 10700000 in
theorem tendsto_crossoverNormalizedQuadraticReadoutLaw_quartic_centered_zero
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (crossoverNormalizedQuadraticReadoutLaw k (l n) (q n) (W n) (hFin n) :
      Measure F[k,l n]) {z | ε < |(crossoverCyclicFrameTaylorCoefficient (q n) 4
        (Real.sqrt (W n) • ginibreFrameCloseCoordinates z) -
          crossoverUnrestrictedQuarticMean k (l n + 1) (q n)) / W n|}) atTop (𝓝 0) := by
  let μ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)
  let s (n : ℕ) := Real.sqrt (W n)
  let A (n : ℕ) (x : F[k,l n]) :=
    crossoverCyclicFrameTaylorCoefficient (q n) 4 (s n • ginibreFrameCloseCoordinates x)
  let B (n : ℕ) (z : U[k,l n]) := crossoverCyclicFrameTaylorCoefficient (q n) 4 (s n • z.2)
  let M (n : ℕ) := crossoverUnrestrictedQuarticMean k (l n + 1) (q n)
  let d (n : ℕ) (z : U[k,l n]) := |A n z.1 - B n z| / W n
  let v (n : ℕ) (z : U[k,l n]) := ((B n z - M n) / W n) ^ 2
  let S (n : ℕ) : Set F[k,l n] := {z | ε < |(A n z - M n) / W n|}
  have hQ (n : ℕ) : Measurable (fun x : F[k,l n+1] ↦
      crossoverCyclicFrameTaylorCoefficient (q n) 4 (s n • x)) :=
    ((continuous_crossoverCyclicFrameTaylorQuartic (q n)).comp
      (continuous_const_smul (s n))).measurable
  have hA (n : ℕ) : Measurable (A n) := (hQ n).comp measurable_ginibreFrameCloseCoordinates
  have hB (n : ℕ) : Measurable (B n) := (hQ n).comp measurable_snd
  have hd (n : ℕ) : Measurable (d n) :=
    (continuous_abs.measurable.comp (((hA n).comp measurable_fst).sub (hB n))).div_const _
  have hv (n : ℕ) : Measurable (v n) := (((hB n).sub_const _).div_const _).pow_const 2
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (((hA n).sub_const _).div_const _))
  have hRat : ∀ᶠ n in atTop, ((l n + 1 : ℕ) : ℝ) ≤ (τ + 1) * W n := by
    filter_upwards [hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hn
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_le_iff₀ (hW n)).mp hn
  have hMean : Tendsto (fun n ↦ ∫ z, d n z ∂μ n) atTop (𝓝 0) := by
    simpa only [d, A, B, s, μ, integral_div] using
      tendsto_integral_abs_crossoverQuarticFrameCoupling_sub_zero q W hδ hδ' hq hBulk hW hWinf l hL hRat k
  have hVar : Tendsto (fun n ↦ ∫ z, v n z ∂μ n) atTop (𝓝 0) :=
    tendsto_integral_sq_crossoverUnrestrictedQuartic_centered_zero q W hδ hδ' hq hBulk hW
      hWinf l hL hRatio k
  have hInt := memLp_crossoverQuarticCoupledFields_eventually q W hδ hδ' hq hBulk hW l hL k
  have hdI : ∀ᶠ n in atTop, Integrable (d n) (μ n) := by
    filter_upwards [hInt] with n hn
    let _ : IsProbabilityMeasure (μ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) (q n) (W n) (ginibreCyclicComplexRowCovariance_bounds
        (hq n) hδ (hBulk n) (hW n) (l n)).1 (k + 1)
    have hDiff : MemLp (fun z : U[k,l n] ↦ A n z.1 - B n z) 2 (μ n) := hn.1.sub hn.2
    exact (hDiff.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs.div_const _
  have hvI : ∀ᶠ n in atTop, Integrable (v n) (μ n) := by
    filter_upwards [hInt] with n hn
    let _ : IsProbabilityMeasure (μ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) (q n) (W n) (ginibreCyclicComplexRowCovariance_bounds
        (hq n) hδ (hBulk n) (hW n) (l n)).1 (k + 1)
    have hDiff : MemLp (fun z : U[k,l n] ↦ B n z - M n) 2 (μ n) := hn.2.sub (memLp_const _)
    unfold v
    simp_rw [div_pow]
    exact hDiff.integrable_sq.div_const _
  have hdT := tendsto_measure_event_lt_of_integral_zero μ d hd
    (fun n z ↦ div_nonneg (abs_nonneg _) (hW n).le) hdI hMean (half_pos hε)
  have hvT := tendsto_measure_event_lt_of_integral_zero μ v hv
    (fun n z ↦ sq_nonneg _) hvI hVar (sq_pos_of_pos (half_pos hε))
  have hBoth : Tendsto (fun n ↦ μ n (Prod.fst ⁻¹' S n)) atTop (𝓝 0) := by
    have hSum := hdT.add hvT
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
    have hSubset : Prod.fst ⁻¹' S n ⊆ {z | ε / 2 < d n z} ∪ {z | (ε / 2) ^ 2 < v n z} := by
      intro z hz
      by_contra hNot
      have hd' : d n z ≤ ε / 2 := le_of_not_gt fun h ↦ hNot (Or.inl h)
      have hv' : v n z ≤ (ε / 2) ^ 2 := le_of_not_gt fun h ↦ hNot (Or.inr h)
      have hL₁ : |(A n z.1 - B n z) / W n| ≤ ε / 2 := by
        rw [abs_div, abs_of_pos (hW n)]
        exact hd'
      have hL₂ : |(B n z - M n) / W n| ≤ ε / 2 := by
        exact (sq_le_sq.mp hv').trans_eq (abs_of_pos (half_pos hε))
      have hz' : ε < |(A n z.1 - M n) / W n| := hz
      rw [show (A n z.1 - M n) / W n =
          (A n z.1 - B n z) / W n + (B n z - M n) / W n by ring] at hz'
      exact (not_lt_of_ge ((abs_add_le _ _).trans ((add_le_add hL₁ hL₂).trans_eq (by ring)))) hz'
    exact (measure_mono hSubset).trans (measure_union_le _ _)
  apply tendsto_crossoverNormalizedQuadraticReadoutLaw_event_zero q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hL W hW hτ hRatio k hFin S hS
  refine hBoth.congr fun n ↦ ?_
  have hK := (ginibreCyclicComplexRowCovariance_bounds (hq n) hδ (hBulk n) (hW n) (l n)).1
  rw [← map_fst_crossoverHierarchicalFrameCoupling (l n) (q n) (W n) hK (k + 1),
    Measure.map_apply measurable_fst (hS n)]

end NHBandPoisson
