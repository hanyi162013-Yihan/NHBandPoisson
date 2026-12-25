module

public import NHBandPoisson.CrossoverPositiveFrameUnitary
public import NHBandPoisson.CrossoverPositiveFramePathLaw
public import NHBandPoisson.CrossoverSchurPinAnnealedTV
public import NHBandPoisson.GinibreRetainedReferenceBound

/-! The mean of the positive continuum Schur source is invariant under
unitary conjugation of its matrix argument at every positive critical
aspect ratio, inherited from the exact finite frame law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem exists_tendsto_lintegral_trueFrame_crossoverPositiveSource_test (k : ℕ) (q : ℕ → ℝ)
    {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    let A n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
    ∃ Q : ProbabilityMeasure X[k+1], Tendsto (fun n ↦ (A n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ (T : M[k+1]) (φ : X[k+1] → ℝ), Continuous φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
        Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (φ (Y n x) * Real.exp (-crossoverSourcePositiveFiniteCost (W n) T x)) ∂μ n)
        atTop (𝓝 (∫⁻ y, ENNReal.ofReal (φ y * Real.exp (-crossoverSourcePositiveContinuumCost T y)) ∂(Q:Measure X[k+1]))) := by
  intro hFin A Y μ
  obtain ⟨Q,hQ,hTest⟩ := exists_tendsto_integral_ginibreFrameNormalizedTruePath k q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,fun T φ hφ hφ₀ hφ₁ ↦ ?_⟩
  let E n := crossoverSourcePositiveFiniteCost (l:=l n) (W n) T
  let C := crossoverSourcePositiveContinuumCost T
  let f n (x : U[k,l n]) := φ (Y n x) * Real.exp (-E n x)
  let b y := φ y * Real.exp (-C y)
  let g n (x : U[k,l n]) := b (Y n x)
  let d n (x : U[k,l n]) := |f n x-g n x|
  have hm n : μ n univ ≤ 1 := ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := ⟨(hm n).trans_lt ENNReal.one_lt_top⟩
  have hE n := measurable_crossoverSourcePositiveFiniteCost (l:=l n) (W n) T
  have hC := continuous_crossoverSourcePositiveContinuumCost T
  have hf n : Measurable (f n) := (hφ.measurable.comp (measurable_crossoverClosedTangentStatePath _ _)).mul (hE n).neg.exp
  have hb : Measurable b := hφ.measurable.mul hC.measurable.neg.exp
  have hg n : Measurable (g n) := hb.comp (measurable_crossoverClosedTangentStatePath _ _)
  have hfn n (x : U[k,l n]) : 0 ≤ E n x := crossoverSourcePositiveFiniteCost_nonneg (Nat.cast_nonneg _) T x
  have hcn y : 0 ≤ C y := crossoverSourcePositiveContinuumCost_nonneg _ _
  have hpos n (x : U[k,l n]) : 0 ≤ f n x := mul_nonneg (hφ₀ _) (Real.exp_nonneg _)
  have hbpos y : 0 ≤ b y := mul_nonneg (hφ₀ _) (Real.exp_nonneg _)
  have hb₁ y : ‖b y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hbpos y)]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hφ₁ y)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hcn y)))
  have hf₁ n (x : U[k,l n]) : ‖f n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hpos n x)]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hφ₁ _)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfn n x)))
  have hIf n : Integrable (f n) (μ n) := Integrable.of_bound (hf n).aestronglyMeasurable 1 (ae_of_all _ (hf₁ n))
  have hIg n : Integrable (g n) (μ n) := Integrable.of_bound (hg n).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ hb₁ (Y n x))
  have hIb : Integrable b (Q:Measure X[k+1]) := Integrable.of_bound hb.aestronglyMeasurable 1 (ae_of_all _ hb₁)
  have hD : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (d n x) ∂μ n) atTop (𝓝 0) := by
    apply tendsto_lintegral_ofReal_of_bounded_two_of_null_events μ hm
    · intro n x
      exact (abs_sub _ _).trans ((add_le_add (hf₁ n x) (hb₁ (Y n x))).trans_eq (by norm_num))
    · intro r hr
      have h := tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null k q hq₀ hδ hδ' hq hBulk
        hQL l W hL hW hWide hτ hRatio hFin _ (tendsto_measureReal_crossoverSourcePositive_actualCost_gt
          q hq₀ hδ hδ' hq hBulk hQL l hL (fun n ↦ (W n:ℝ)) (fun n ↦ by exact_mod_cast hW n)
          hWide hτ hRatio k hFin T hr)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ zero_le)
      refine .of_forall fun n ↦ measure_mono ?_
      intro x hx
      change r < |E n x-C (Y n x)|
      apply lt_of_lt_of_le (show r < d n x from hx)
      change |φ (Y n x)*Real.exp (-E n x)-φ (Y n x)*Real.exp (-C (Y n x))| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hφ₀ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ₁ _)).trans
        (abs_crossoverSource_exp_neg_sub_le_abs (hfn n x) (hcn (Y n x)))
  have hDr : Tendsto (fun n ↦ ∫ x, d n x ∂μ n) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by norm_num : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hD
    simp only [Function.comp_def,ENNReal.toReal_zero] at h
    refine h.congr fun n ↦ ?_
    have hId : Integrable (d n) (μ n) := ((hIf n).sub (hIg n)).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hId (ae_of_all _ fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  let K := BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ ((b y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp (hφ.mul hC.neg.rexp)) 1
    (fun y ↦ (Complex.norm_real _).le.trans (hb₁ y))
  have hTest' := Complex.continuous_re.continuousAt.tendsto.comp (hTest K)
  have hG : Tendsto (fun n ↦ ∫ x, g n x ∂μ n) atTop (𝓝 (∫ y, b y ∂(Q:Measure X[k+1]))) := by
    change Tendsto (fun n ↦ (∫ x, ((g n x:ℝ):ℂ) ∂μ n).re) atTop (𝓝 (∫ y, ((b y:ℝ):ℂ) ∂(Q:Measure X[k+1])).re) at hTest'
    simpa only [integral_complex_ofReal,Complex.ofReal_re] using hTest'
  have hF : Tendsto (fun n ↦ ∫ x, f n x ∂μ n) atTop (𝓝 (∫ y, b y ∂(Q:Measure X[k+1]))) := by
    apply tendsto_of_tendsto_of_dist hG
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hDr
    intro n
    rw [Real.dist_eq,abs_sub_comm,← integral_sub (hIf n) (hIg n)]
    exact abs_integral_le_integral_abs
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hF
  rw [ofReal_integral_eq_lintegral_ofReal hIb (ae_of_all _ hbpos)] at he
  exact he.congr fun n ↦ ofReal_integral_eq_lintegral_ofReal (hIf n) (ae_of_all _ (hpos n))

theorem exists_tendsto_lintegral_trueFrame_crossoverPositiveSource (k : ℕ) (q : ℕ → ℝ)
    {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ' (hq n) (hBulk n)
      (by exact_mod_cast hW n : 0 < (W n:ℝ))
    let A n := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
    ∃ Q : ProbabilityMeasure X[k+1], Tendsto (fun n ↦ (A n).map (Y n)) atTop (𝓝 Q) ∧
      ∀ T : M[k+1], Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost (W n) T x)) ∂μ n)
        atTop (𝓝 (∫⁻ y, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost T y)) ∂(Q:Measure X[k+1]))) := by
  intro hFin A Y μ
  obtain ⟨Q,hQ,h⟩ := exists_tendsto_lintegral_trueFrame_crossoverPositiveSource_test k q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  refine ⟨Q,hQ,fun T ↦ ?_⟩
  simpa only [one_mul] using h T (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)

theorem lintegral_crossoverSourcePositiveContinuumCost_unitary_of_limit
    {k : ℕ} (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n, 0 < W n)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (Q : ProbabilityMeasure X[k+1])
    (hQ : let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ' (hq n) (hBulk n)
            (by exact_mod_cast hW n : 0 < (W n:ℝ))
          Tendsto (fun n ↦ ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize).map
            (crossoverClosedTangentStatePath (k+1) (l n))) atTop (𝓝 Q))
    (u : ComplexUnitary (Fin (k+1))) (T : M[k+1]) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost (u.valᴴ*T*u.val) x)) ∂(Q:Measure X[k+1])) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveContinuumCost T x)) ∂(Q:Measure X[k+1]) := by
  obtain ⟨P,hP,hTest⟩ := exists_tendsto_lintegral_trueFrame_crossoverPositiveSource k q hq₀ hδ hδ' hq hBulk hQL
    l W hL hW hWide hτ hRatio
  obtain rfl := tendsto_nhds_unique hP hQ
  apply tendsto_nhds_unique (hTest (u.valᴴ*T*u.val))
  apply (hTest T).congr'
  filter_upwards [hL.eventually_ge_atTop 2] with n hn
  exact (lintegral_crossoverSourcePositiveFiniteCost_unitary (W n) (hq n) hδ hδ' (hBulk n) (hW n)
    (by omega : 3≤l n+1) u T).symm

end NHBandPoisson
