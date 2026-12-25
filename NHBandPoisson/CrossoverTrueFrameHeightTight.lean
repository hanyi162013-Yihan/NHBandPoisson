module

public import NHBandPoisson.CrossoverPositiveFramePathLaw
public import NHBandPoisson.CrossoverSourcePositiveAnchoredLimit
public import NHBandPoisson.CrossoverSourcePositiveMassCross
public import NHBandPoisson.GinibreRetainedReferenceBound

/-! The maximum frame height and inverse anchored height are bounded in probability under
the actual normalized positive critical law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "H[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem exists_prefix_size (k : ℕ) :
    ∃ b : X[k+1] → ℝ, Continuous b ∧ ∀ x t,
      max ‖crossoverSourcePositivePrefixPath (k+1) x t‖ ‖(crossoverSourcePositivePrefixPath (k+1) x t)⁻¹‖ ≤ b x := by
  let P := crossoverSourcePositivePrefixPath (k+1)
  have hP : Continuous P := continuous_crossoverSourcePositivePrefixPath _
  let f (s : X[k+1] × unitInterval) := (P s.1 s.2)⁻¹
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h := (hP.comp continuous_fst).eval (continuous_snd (X:=X[k+1]) (Y:=unitInterval))
    apply ContinuousAt.comp _ h.continuousAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_crossoverSourcePositivePrefixPath _ s.1 s.2)).ne_zero
  let J (x : X[k+1]) : C(unitInterval,M[k+1]) :=
    ⟨fun t ↦ f (x,t),hf.comp (continuous_const.prodMk continuous_id)⟩
  have hJ : Continuous J := ContinuousMap.continuous_of_continuous_uncurry J hf
  exact ⟨fun x ↦ max ‖P x‖ ‖J x‖,hP.norm.max hJ.norm,fun x t ↦
    max_le_max (ContinuousMap.norm_coe_le_norm (P x) t) (ContinuousMap.norm_coe_le_norm (J x) t)⟩

private theorem height_tight_of_tests {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]
    (μ : ∀ n, Measure (H n)) [∀ n, IsFiniteMeasure (μ n)] (Y : ∀ n, H n → D)
    (hY : ∀ n, Measurable (Y n)) (Q : ProbabilityMeasure D)
    (hT : ∀ g : BoundedContinuousFunction D ℂ, Tendsto (fun n ↦ ∫ x, g (Y n x) ∂μ n)
      atTop (𝓝 (∫ x, g x ∂(Q:Measure D)))) (b : D → ℝ) (hb : Continuous b) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ᶠ n in atTop, μ n {x | B < b (Y n x)} ≤ ENNReal.ofReal p := by
  let f (j : ℕ) (x : D) := min 1 (max 0 (b x-j))
  have hc j : Continuous (f j) := continuous_const.min (continuous_const.max (hb.sub continuous_const))
  have hf j x : 0 ≤ f j x := le_min zero_le_one (le_max_left _ _)
  have hfn j x : ‖f j x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hf j x)]; exact min_le_left _ _
  let K j := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : D ↦ ((f j x:ℝ):ℂ))
    (Complex.continuous_ofReal.comp (hc j)) 1 (fun x ↦ by rw [Complex.norm_real]; exact hfn j x)
  have hZ : Tendsto (fun j ↦ ∫ x, f j x ∂(Q:Measure D)) atTop (𝓝 0) := by
    rw [← show (∫ _x : D, (0:ℝ) ∂(Q:Measure D)) = 0 from integral_zero ..]
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
      (fun j ↦ (hc j).aestronglyMeasurable) (integrable_const 1) (fun j ↦ ae_of_all _ (hfn j))
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (b x)] with j hj
    simp [f,max_eq_left (sub_nonpos.mpr hj)]
  obtain ⟨j,hj⟩ := (hZ.eventually_lt_const hp).exists
  have h := Complex.continuous_re.continuousAt.tendsto.comp (hT (K j))
  change Tendsto (fun n ↦ (∫ x, ((f j (Y n x):ℝ):ℂ) ∂μ n).re) atTop (𝓝 (∫ x, ((f j x:ℝ):ℂ) ∂(Q:Measure D)).re) at h
  simp only [integral_complex_ofReal,Complex.ofReal_re] at h
  refine ⟨(j:ℝ)+1,by positivity,?_⟩
  filter_upwards [h.eventually_le_const hj] with n hn
  let S := {x | (j:ℝ)+1 < b (Y n x)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hb.measurable.comp (hY n))
  have hI : Integrable (fun x ↦ f j (Y n x)) (μ n) :=
    Integrable.of_bound ((hc j).measurable.comp (hY n)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ hfn j (Y n x))
  calc
    _ = ∫⁻ _x in S, (1:ℝ≥0∞) ∂μ n := by simp [S]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (f j (Y n x)) ∂μ n := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have hh : 1 ≤ b (Y n x)-j := by change (j:ℝ)+1 < b (Y n x) at hx; linarith
      rw [show f j (Y n x) = 1 from min_eq_left (hh.trans (le_max_right _ _)),ENNReal.ofReal_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (f j (Y n x)) ∂μ n := lintegral_mono_set (subset_univ _) |>.trans_eq (by simp)
    _ ≤ _ := by rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦ hf j (Y n x))]; exact ENNReal.ofReal_le_ofReal hn

theorem exists_trueFrame_anchoredPrefix_height_tube
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ᶠ n in atTop, ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
      {x | ∃ i, B < max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖} ≤ ENNReal.ofReal p := by
  obtain ⟨Q,_,hT⟩ := exists_tendsto_integral_ginibreFrameNormalizedTruePath k q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio
  let μ n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
  let Y n := crossoverClosedTangentStatePath (k+1) (l n)
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨b,hb,hSup⟩ := exists_prefix_size k
  obtain ⟨B,hB,hTail⟩ := height_tight_of_tests μ Y (fun n ↦ measurable_crossoverClosedTangentStatePath _ _) Q hT b hb hp
  refine ⟨B,hB,?_⟩
  filter_upwards [hTail] with n hn
  refine (measure_mono ?_).trans hn
  rintro x ⟨i,hi⟩
  refine hi.trans_le ?_
  have h := hSup (Y n x) (crossoverGridEndpoint (l n) i.castSucc)
  rw [show crossoverSourcePositivePrefixPath (k+1) (Y n x) (crossoverGridEndpoint (l n) i.castSucc) = _ from
    crossoverPositiveShearPathWeight_closedTangentState_at_grid _ _ x i] at h
  exact h

theorem exists_trueFrame_physicalPrefix_and_inverse_height_tube
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ᶠ n in atTop, ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
      {x | ∃ i, B < max ‖ginibreFramePhysicalPrefix x i‖ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖} ≤ ENNReal.ofReal p := by
  obtain ⟨B,hB,hTail⟩ := exists_trueFrame_anchoredPrefix_height_tube
    k q hq₀ hδ hδ' hq hBulk hQL l W hL hW hWide hτ hRatio hp
  refine ⟨max (Real.sqrt (k+1:ℝ)*B^2) (B^2), (by positivity : 0<B^2).trans_le (le_max_right _ _),?_⟩
  filter_upwards [hTail] with n hn
  refine (measure_mono ?_).trans hn
  rintro x ⟨i,hi⟩
  by_contra hx
  have hA j : max ‖ginibreFrameAnchoredPrefix x j‖ ‖(ginibreFrameAnchoredPrefix x j)⁻¹‖ ≤ B :=
    le_of_not_gt (fun h ↦ hx ⟨j,h⟩)
  have hGi j := (le_max_right _ _).trans (hA j)
  have hG := (le_max_left _ _).trans (hA i)
  have hN := (norm_mul_le _ _).trans (mul_le_mul (norm_ginibreSourcePositive_massRoot_inv_le x hGi) hG
    (norm_nonneg _) (by positivity))
  have hInv : ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤B^2 := by
    change ‖(ginibreMassNormalizedFrame (l n) _ i)⁻¹‖ ≤ _
    have hUnits (j : Fin (l n+1)) : IsUnit (ginibreFrameAnchoredPrefix x j) :=
      (ginibreFrameActualTangentPrefix x j).isUnit
    rw [ginibreMassNormalizedFrame_inv (l n) _ hUnits i]
    apply (norm_mul_le _ _).trans
    rw [pow_two]
    exact mul_le_mul (hGi i) (norm_ginibreFrameMassRoot_le (l n) _ hUnits hB.le
      (fun j ↦ (le_max_left _ _).trans (hA j))) (norm_nonneg _) hB.le
  have hNorm : ‖ginibreFramePhysicalPrefix x i‖≤Real.sqrt (k+1:ℝ)*B^2 := hN.trans_eq (by ring)
  exact (not_lt_of_ge (max_le_max hNorm hInv)) hi

theorem exists_trueFrame_physicalPrefix_height_tube
    (k : ℕ) (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) {p : ℝ} (hp : 0 < p) :
    ∃ B > 0, ∀ᶠ n in atTop, ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) (q n)
      {x | ∃ i, B < ‖ginibreFramePhysicalPrefix x i‖} ≤ ENNReal.ofReal p := by
  obtain ⟨B,hB,hTail⟩ := exists_trueFrame_physicalPrefix_and_inverse_height_tube
    k q hq₀ hδ hδ' hq hBulk hQL l W hL hW hWide hτ hRatio hp
  refine ⟨B,hB,?_⟩
  filter_upwards [hTail] with n hn
  refine (measure_mono ?_).trans hn
  rintro x ⟨i,hi⟩
  exact ⟨i,hi.trans_le (le_max_left _ _)⟩

end NHBandPoisson
