module

public import NHBandPoisson.DiskLaplaceComparison

/-! Quantitative Laplace comparison for coupled configurations from a
uniform expected disk count estimate. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology BigOperators

namespace NHBandPoisson

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

theorem integrable_configurationDiskCount (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → I → ℂ} (hX : Measurable X) (z : ℂ) (r : ℝ) :
    Integrable (fun p ↦ configurationDiskCount (X p) z r) μ := by
  apply Integrable.of_bound (measurable_configurationDiskCount X hX z r).aestronglyMeasurable
    (Fintype.card I)
  exact Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (configurationDiskCount_nonneg _ _ _)]
    exact configurationDiskCount_le_card _ _ _

theorem integrable_configurationLaplace (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → I → ℂ} (hX : Measurable X) {f : ℂ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ w, 0 ≤ f w) :
    Integrable (fun p ↦ Real.exp (-(∑ i, f (X p i)))) μ := by
  have hS : Measurable (fun p ↦ ∑ i, f (X p i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hf.comp ((measurable_pi_apply i).comp hX)
  have hExp : Measurable (fun p ↦ Real.exp (-(∑ i, f (X p i)))) :=
    Real.measurable_exp.comp hS.neg
  apply Integrable.of_bound hExp.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ hf₀ _))

set_option maxHeartbeats 1100000 in
private theorem integral_abs_configurationFunction_sub_le_of_diskComparison
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → I → ℂ} {Y : Ω → J → ℂ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℂ → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) (hf₀ : ∀ w, 0 ≤ f w)
    {R r ε M Δ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hF : ∀ w, R < ‖w‖ → f w = 0)
    (hApprox : ∀ w, |diskSmoothedTest f r w - f w| ≤ ε)
    (hMass : (∫ p, configurationDiskCount (X p) 0 (R+r) +
      configurationDiskCount (Y p) 0 (R+r) ∂μ) ≤ M)
    (hDiff : ∀ z, f z ≠ 0 →
      (∫ p, |configurationDiskCount (X p) z r - configurationDiskCount (Y p) z r| ∂μ) ≤ Δ)
    (φ : ℝ → ℝ) (hContraction : ∀ a b : ℝ, 0≤a → 0≤b → |φ a-φ b|≤|a-b|)
    (hP : Integrable (fun p ↦ φ (∑ i, f (X p i))) μ)
    (hQ : Integrable (fun p ↦ φ (∑ j, f (Y p j))) μ) :
    (∫ p, |φ (∑ i, f (X p i))-φ (∑ j, f (Y p j))| ∂μ) ≤
        ε*M + (Real.pi*r^2)⁻¹ * ((∫ z, |f z|) * Δ) := by
  let G (p : Ω) := configurationDiskCount (X p) 0 (R+r) + configurationDiskCount (Y p) 0 (R+r)
  let D (p : Ω × ℂ) := |configurationDiskCount (X p.1) p.2 r - configurationDiskCount (Y p.1) p.2 r|
  let K (p : Ω × ℂ) := |f p.2| * D p
  let k := (Real.pi*r^2)⁻¹
  let P (p : Ω) := φ (∑ i, f (X p i))
  let Q (p : Ω) := φ (∑ j, f (Y p j))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hfI : Integrable f (volume : Measure ℂ) := hf.integrable_of_hasCompactSupport hCompact
  have hG : Integrable G μ :=
    (integrable_configurationDiskCount μ hX 0 (R+r)).add
      (integrable_configurationDiskCount μ hY 0 (R+r))
  have hD : Measurable D := continuous_abs.measurable.comp
    ((measurable_configurationDiskCount_joint X hX r).sub
      (measurable_configurationDiskCount_joint Y hY r))
  have hFabs : Measurable (fun p : Ω × ℂ ↦ |f p.2|) :=
    continuous_abs.measurable.comp (hf.measurable.comp measurable_snd)
  have hK : Measurable K := hFabs.mul hD
  have hDi (p : Ω × ℂ) : D p ≤ (Fintype.card I : ℝ) + Fintype.card J := by
    unfold D
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (configurationDiskCount_nonneg _ _ _),
      abs_of_nonneg (configurationDiskCount_nonneg _ _ _)]
    exact add_le_add (configurationDiskCount_le_card _ _ _) (configurationDiskCount_le_card _ _ _)
  have hKI : Integrable K (μ.prod volume) := by
    apply (hfI.abs.mul_const ((Fintype.card I : ℝ) + Fintype.card J)).comp_snd μ
      |>.mono' hK.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun p ↦ ?_
    change ‖K p‖ ≤ |f p.2| * ((Fintype.card I : ℝ) + Fintype.card J)
    have hK0 : 0 ≤ K p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_left (hDi p) (abs_nonneg _)
  have hKbound : (∫ p : Ω × ℂ, K p ∂μ.prod volume) ≤ (∫ z, |f z|)*Δ := by
    rw [integral_prod_symm _ hKI, ← integral_mul_const]
    apply integral_mono_ae hKI.integral_prod_right (hfI.abs.mul_const Δ)
    refine Filter.Eventually.of_forall fun z ↦ ?_
    change (∫ p, |f z| * D (p,z) ∂μ) ≤ |f z| * Δ
    rw [integral_const_mul]
    by_cases hz : f z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hDiff z hz) (abs_nonneg _)
  have hPoint (p : Ω) :
      |P p - Q p| ≤ ε * G p + k * ∫ z, K (p,z) := by
    have hX₀ := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ hf₀ (X p i))
    have hY₀ := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ hf₀ (Y p j))
    refine (hContraction _ _ hX₀ hY₀).trans ?_
    let a := ∑ i, f (X p i)
    let b := ∑ i, diskSmoothedTest f r (X p i)
    let c := ∑ j, diskSmoothedTest f r (Y p j)
    let d := ∑ j, f (Y p j)
    have hxb : |a-b| ≤ ε*configurationDiskCount (X p) 0 (R+r) :=
      abs_sum_test_sub_diskSmoothed_le (X p) f hr hF hApprox
    have hyb : |c-d| ≤ ε*configurationDiskCount (Y p) 0 (R+r) := by
      rw [abs_sub_comm]
      exact abs_sum_test_sub_diskSmoothed_le (Y p) f hr hF hApprox
    have hbd : |b-c| ≤ k * ∫ z, K (p,z) :=
      abs_sum_diskSmoothed_sub_le (X p) (Y p) f hfI hr
    change |a-d| ≤ _
    calc
      _ ≤ |a-b| + (|b-c|+|c-d|) :=
        (abs_sub_le a b d).trans (add_le_add_right (abs_sub_le b c d) _)
      _ ≤ _ := by
        unfold G
        rw [mul_add]
        exact (add_le_add hxb (add_le_add hbd hyb)).trans_eq (by ring)
  have hMain :
      (∫ p, |P p - Q p| ∂μ) ≤ ∫ p, (ε*G p + k*(∫ z : ℂ, K (p,z))) ∂μ := by
    exact integral_mono_ae ((hP.sub hQ).abs)
      ((hG.const_mul ε).add (hKI.integral_prod_left.const_mul k))
      (Filter.Eventually.of_forall hPoint)
  change (∫ p, |P p-Q p| ∂μ)≤_
  calc
    _ ≤ _ := hMain
    _ = ε*(∫ p, G p ∂μ) + k*(∫ p : Ω × ℂ, K p ∂μ.prod volume) := by
      rw [integral_add (hG.const_mul ε) (hKI.integral_prod_left.const_mul k),
        integral_const_mul, integral_const_mul, integral_prod _ hKI]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hMass hε) (mul_le_mul_of_nonneg_left hKbound hk)

private theorem abs_integral_configurationFunction_sub_le_of_diskComparison
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → I → ℂ} {Y : Ω → J → ℂ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℂ → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) (hf₀ : ∀ w, 0 ≤ f w)
    {R r ε M Δ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hF : ∀ w, R < ‖w‖ → f w = 0)
    (hApprox : ∀ w, |diskSmoothedTest f r w - f w| ≤ ε)
    (hMass : (∫ p, configurationDiskCount (X p) 0 (R+r) +
      configurationDiskCount (Y p) 0 (R+r) ∂μ) ≤ M)
    (hDiff : ∀ z, f z ≠ 0 →
      (∫ p, |configurationDiskCount (X p) z r - configurationDiskCount (Y p) z r| ∂μ) ≤ Δ)
    (φ : ℝ → ℝ) (hContraction : ∀ a b : ℝ, 0≤a → 0≤b → |φ a-φ b|≤|a-b|)
    (hP : Integrable (fun p ↦ φ (∑ i, f (X p i))) μ)
    (hQ : Integrable (fun p ↦ φ (∑ j, f (Y p j))) μ) :
    |(∫ p, φ (∑ i, f (X p i)) ∂μ) -
      (∫ p, φ (∑ j, f (Y p j)) ∂μ)| ≤
        ε*M + (Real.pi*r^2)⁻¹ * ((∫ z, |f z|) * Δ) := by
  have h := integral_abs_configurationFunction_sub_le_of_diskComparison μ hX hY hf hCompact hf₀
    hr hε hF hApprox hMass hDiff φ hContraction hP hQ
  rw [← integral_sub hP hQ]
  exact abs_integral_le_integral_abs.trans h

/-- A uniform disk error over the support of the test bounds the difference
of Laplace functionals, with the smoothing error controlled by the expected
count in the larger disk. -/
theorem abs_configurationLaplace_sub_le_of_diskComparison
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → I → ℂ} {Y : Ω → J → ℂ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℂ → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) (hf₀ : ∀ w, 0 ≤ f w)
    {R r ε M Δ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hF : ∀ w, R < ‖w‖ → f w = 0)
    (hApprox : ∀ w, |diskSmoothedTest f r w - f w| ≤ ε)
    (hMass : (∫ p, configurationDiskCount (X p) 0 (R+r) +
      configurationDiskCount (Y p) 0 (R+r) ∂μ) ≤ M)
    (hDiff : ∀ z, f z ≠ 0 →
      (∫ p, |configurationDiskCount (X p) z r - configurationDiskCount (Y p) z r| ∂μ) ≤ Δ) :
    |(∫ p, Real.exp (-(∑ i, f (X p i))) ∂μ) -
      (∫ p, Real.exp (-(∑ j, f (Y p j))) ∂μ)| ≤
        ε*M + (Real.pi*r^2)⁻¹ * ((∫ z, |f z|) * Δ) :=
  abs_integral_configurationFunction_sub_le_of_diskComparison μ hX hY hf hCompact hf₀ hr hε
    hF hApprox hMass hDiff (fun a ↦ Real.exp (-a))
    (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (integrable_configurationLaplace μ hX hf.measurable hf₀)
    (integrable_configurationLaplace μ hY hf.measurable hf₀)

theorem integrable_configurationTest_sum (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → I → ℂ} (hX : Measurable X) {f : ℂ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ w, 0 ≤ f w) (hf₁ : ∀ w, f w ≤ 1) :
    Integrable (fun p ↦ ∑ i, f (X p i)) μ := by
  have hS : Measurable (fun p ↦ ∑ i, f (X p i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hf.comp ((measurable_pi_apply i).comp hX)
  apply Integrable.of_bound hS.aestronglyMeasurable (Fintype.card I)
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hf₀ _)]
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := Finset.sum_le_sum fun _ _ ↦ hf₁ _
    _ = _ := by simp

/-- The same disk comparison controls the expected first moment of a bounded
continuous test, including the linearized Laplace test. -/
theorem abs_configurationTest_sub_le_of_diskComparison
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → I → ℂ} {Y : Ω → J → ℂ} (hX : Measurable X) (hY : Measurable Y)
    {f : ℂ → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f)
    (hf₀ : ∀ w, 0 ≤ f w) (hf₁ : ∀ w, f w ≤ 1)
    {R r ε M Δ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hF : ∀ w, R < ‖w‖ → f w = 0)
    (hApprox : ∀ w, |diskSmoothedTest f r w - f w| ≤ ε)
    (hMass : (∫ p, configurationDiskCount (X p) 0 (R+r) +
      configurationDiskCount (Y p) 0 (R+r) ∂μ) ≤ M)
    (hDiff : ∀ z, f z ≠ 0 →
      (∫ p, |configurationDiskCount (X p) z r - configurationDiskCount (Y p) z r| ∂μ) ≤ Δ) :
    |(∫ p, ∑ i, f (X p i) ∂μ) - (∫ p, ∑ j, f (Y p j) ∂μ)| ≤
        ε*M + (Real.pi*r^2)⁻¹ * ((∫ z, |f z|) * Δ) :=
  abs_integral_configurationFunction_sub_le_of_diskComparison μ hX hY hf hCompact hf₀ hr hε
    hF hApprox hMass hDiff id (fun _ _ _ _ ↦ le_rfl)
    (integrable_configurationTest_sum μ hX hf.measurable hf₀ hf₁)
    (integrable_configurationTest_sum μ hY hf.measurable hf₀ hf₁)


theorem configurationDiskCount_mono_radius {J : Type*} [Fintype J]
    (w : J → ℂ) (z : ℂ) {r R : ℝ} (h : r≤R) :
    configurationDiskCount w z r≤configurationDiskCount w z R := by
  unfold configurationDiskCount
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : w j∈ball z r
  · rw [indicator_of_mem hj,indicator_of_mem (ball_subset_ball h hj)]
  · rw [indicator_of_notMem hj]
    by_cases hj' : w j∈ball z R <;> simp [hj']

set_option maxHeartbeats 1000000 in
/-- Expected disk count errors tending to zero, together with bounded
expected local counts, transfer continuous tests under any contraction
on the nonnegative test sums. -/
theorem tendsto_integral_abs_configurationFunction_sub_zero
    {Ω I J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → I n → ℂ) (Y : (n : ℕ) → Ω n → J n → ℂ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hMass : ∀ R>0, ∃ M≥0, ∀ᶠ n in atTop,
      (∫ p, configurationDiskCount (X n p) 0 R + configurationDiskCount (Y n p) 0 R ∂μ n) ≤ M)
    (hDiff : ∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
      (∫ p, |configurationDiskCount (X n p) u r - configurationDiskCount (Y n p) u r| ∂μ n) ≤ ε)
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w)
    (φ : ℝ → ℝ) (hContr : ∀ a b : ℝ, 0≤a → 0≤b → |φ a-φ b|≤|a-b|)
    (hP : ∀ n, Integrable (fun p ↦ φ (∑ i, f (X n p i))) (μ n))
    (hQ : ∀ n, Integrable (fun p ↦ φ (∑ j, f (Y n p j))) (μ n)) :
    Tendsto (fun n ↦ ∫ p, |φ (∑ i, f (X n p i))-φ (∑ j, f (Y n p j))| ∂μ n) atTop (𝓝 0) := by
  obtain ⟨R,hR,hSupport⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  have hSupp (w : ℂ) (hw : f w ≠ 0) : ‖w‖≤R := by
    have h := hSupport (subset_tsupport _ (Function.mem_support.mpr hw))
    exact (by simpa only [mem_ball,dist_zero_right] using h : ‖w‖<R).le
  obtain ⟨M,hM,hMbd⟩ := hMass (R+1) (by positivity)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e₁ := ε/(4*(1+M))
  have he₁ : 0<e₁ := by unfold e₁; positivity
  obtain ⟨ρ,hρ,hApprox⟩ := diskSmoothedTest_uniform_approx hf hCpt he₁
  let r := min 1 ρ
  have hr : 0<r := lt_min zero_lt_one hρ
  have hr₁ : r≤1 := min_le_left _ _
  let k := (Real.pi*r^2)⁻¹
  have hk : 0≤k := by unfold k; positivity
  let A : ℝ := ∫ w : ℂ, |f w|
  have hA : 0≤A := integral_nonneg fun _ ↦ abs_nonneg _
  let e₂ := ε/(4*(1+k*A))
  have he₂ : 0<e₂ := by unfold e₂; positivity
  filter_upwards [hMbd,hDiff R hR r hr e₂ he₂] with n hM₁ hDif
  have hRad : R+r≤R+1 := add_le_add le_rfl hr₁
  have hM' :
      (∫ p, configurationDiskCount (X n p) 0 (R+r) + configurationDiskCount (Y n p) 0 (R+r) ∂μ n)≤M := by
    refine (integral_mono
      ((integrable_configurationDiskCount (μ n) (hX n) 0 (R+r)).add
        (integrable_configurationDiskCount (μ n) (hY n) 0 (R+r)))
      ((integrable_configurationDiskCount (μ n) (hX n) 0 (R+1)).add
        (integrable_configurationDiskCount (μ n) (hY n) 0 (R+1))) (fun p ↦ ?_)).trans hM₁
    exact add_le_add (configurationDiskCount_mono_radius (X n p) 0 hRad)
      (configurationDiskCount_mono_radius (Y n p) 0 hRad)
  have hCompare := integral_abs_configurationFunction_sub_le_of_diskComparison
    (μ n) (hX n) (hY n) hf hCpt hf₀ hr he₁.le
    (fun w hw ↦ by by_contra h₀; exact (not_lt_of_ge (hSupp w h₀)) hw)
    (hApprox r hr (min_le_right _ _)) hM' (fun u hu ↦ hDif u (hSupp u hu)) φ hContr (hP n) (hQ n)
  have hSmall (t : ℝ) (ht : 0≤t) : (ε/(4*(1+t)))*t≤ε/4 := by
    have he : (ε/(4*(1+t)))*t = (ε/4)*(t/(1+t)) := by field_simp
    rw [he]
    have hFrac : t/(1+t)≤1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left hFrac (by positivity)).trans_eq (mul_one _)
  have h₁ : e₁*M≤ε/4 := hSmall M hM
  have h₂ : k*(A*e₂)≤ε/4 := by
    rw [mul_comm A,← mul_assoc,mul_comm k,mul_assoc]
    exact hSmall (k*A) (mul_nonneg hk hA)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact hCompare.trans_lt (by change e₁*M+k*(A*e₂)<ε; linarith)

theorem tendsto_abs_configurationFunction_sub_zero
    {Ω I J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → I n → ℂ) (Y : (n : ℕ) → Ω n → J n → ℂ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hMass : ∀ R>0, ∃ M≥0, ∀ᶠ n in atTop,
      (∫ p, configurationDiskCount (X n p) 0 R + configurationDiskCount (Y n p) 0 R ∂μ n) ≤ M)
    (hDiff : ∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖≤R →
      (∫ p, |configurationDiskCount (X n p) u r - configurationDiskCount (Y n p) u r| ∂μ n) ≤ ε)
    {f : ℂ → ℝ} (hf : Continuous f) (hCpt : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w)
    (φ : ℝ → ℝ) (hContr : ∀ a b : ℝ, 0≤a → 0≤b → |φ a-φ b|≤|a-b|)
    (hP : ∀ n, Integrable (fun p ↦ φ (∑ i, f (X n p i))) (μ n))
    (hQ : ∀ n, Integrable (fun p ↦ φ (∑ j, f (Y n p j))) (μ n)) :
    Tendsto (fun n ↦ |(∫ p, φ (∑ i, f (X n p i)) ∂μ n) -
      (∫ p, φ (∑ j, f (Y n p j)) ∂μ n)|) atTop (𝓝 0) := by
  have h := tendsto_integral_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hf hCpt hf₀ φ hContr hP hQ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun n ↦ ?_) h
  rw [← integral_sub (hP n) (hQ n)]
  exact abs_integral_le_integral_abs


end NHBandPoisson
