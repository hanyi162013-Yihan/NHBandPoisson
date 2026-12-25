module

public import NHBandPoisson.CrossoverWeightedFiniteJointPathTests
public import NHBandPoisson.CrossoverSourceJointMovingTests

/-! Uniform approximation on compact sets is sufficient for a moving
test under the finite positive and signed compact path laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace NHBandPoisson

set_option maxHeartbeats 6800000 in
theorem tendsto_integral_crossoverFinitePath_jointWeightedMovingTests
    {X Y : Type*} [Nonempty X] [MetricSpace X] [MetricSpace Y]
    [SecondCountableTopology X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Ω Λ : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSpace (Λ n)]
    [∀ n,Nonempty (Λ n)]
    (μ : ∀ n,Measure (Λ n)) (r : ∀ n,Λ n→X) (hr : ∀ n,Measurable (r n))
    (hFin : ∀ᶠ n in atTop,μ n univ<⊤) {A : FiniteMeasure X} (hA : A≠0)
    (hTests : ∀ f : X→ᵇℂ,Tendsto (fun n ↦ ∫ x,f (r n x) ∂μ n) atTop
      (𝓝 (∫ x,f x ∂(A:Measure X))))
    (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)] (ν₀ : Measure Y)
    (p : ∀ n,Ω n→Y) (hp : ∀ n,Measurable (p n))
    (w : ∀ n,Ω n→ℂ) (hw : ∀ n,Measurable (w n))
    (w₀ : Y→ℂ) (hw₀ : Measurable w₀) (hI₀ : Integrable w₀ ν₀)
    {C : ℝ} (hC : 0≤C)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ y,‖w n y‖ ∂ν n)≤C)
    (hTight : ∀ ε>0,∃ K : Set Y,IsCompact K ∧
      ∀ᶠ n in atTop,(∫ y in (p n) ⁻¹' Kᶜ,‖w n y‖ ∂ν n)≤ε)
    (hWeak : ∀ g : Y→ᵇℂ,Tendsto (fun n ↦ ∫ y,w n y*g (p n y) ∂ν n) atTop
      (𝓝 (∫ y,w₀ y*g y ∂ν₀)))
    (f : (X×Y)→ᵇℂ) (F : ℕ→X×Y→ℂ) (hF : ∀ n,Measurable (F n))
    {B : ℝ} (hB : 0≤B) (hBound : ∀ n z,‖F n z‖≤B)
    (hNear : ∀ K : Set (X×Y),IsCompact K → ∀ ε>0,
      ∀ᶠ n in atTop,∀ z∈K,‖F n z-f z‖≤ε) :
    Tendsto (fun n ↦ ∫ x,(∫ y,w n y*F n (r n x,p n y) ∂ν n) ∂μ n) atTop
      (𝓝 (∫ x,(∫ y,w₀ y*f (x,y) ∂ν₀) ∂(A:Measure X))) := by
  obtain ⟨P,hP,hMass,hIntegral⟩ := exists_crossoverNormalizedPathMeasure_of_finite_tests μ r hr hFin hA hTests
  let E n (z : X×Y) := F n z-f z
  have hE n : Measurable (E n) := (hF n).sub f.continuous.measurable
  have hEB n z : ‖E n z‖≤B+‖f‖ :=
    (norm_sub_le _ _).trans (add_le_add (hBound n z) (f.norm_coe_le_norm z))
  have hDiff := tendsto_integral_crossoverSource_jointWeightedMovingError hP ν p hp w hC hI hTight
    E (by positivity) hEB hNear
  have hDiff' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hMass).mul hDiff
  rw [mul_zero] at hDiff'
  have hZero : Tendsto (fun n ↦ ∫ x,(∫ y,w n y*E n (r n x,p n y) ∂ν n) ∂μ n) atTop (𝓝 0) := by
    refine hDiff'.congr' ?_
    filter_upwards [hIntegral] with n hn
    exact (hn _ (measurable_crossoverSource_movingSlice (ν n) (p n) (hp n) (w n) (hw n) (E n) (hE n))).symm
  have hFixed := tendsto_integral_crossoverFinitePath_jointWeightedTests μ r hr hFin hA hTests
    ν ν₀ p hp w hw w₀ hw₀ hI₀ hC hI hTight hWeak f
  have h := hZero.add hFixed
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hFin,hI] with n hFin' hn
  let : IsFiniteMeasure (μ n) := ⟨hFin'⟩
  have hInner (g : X×Y→ℂ) (hg : Measurable g) {V : ℝ}
      (hV : ∀ z,‖g z‖≤V) (x : X) : Integrable (fun y ↦ w n y*g (x,p n y)) (ν n) := by
    have hMeas : Measurable (fun y ↦ w n y*g (x,p n y)) :=
      (hw n).mul (hg.comp (measurable_const.prodMk (hp n)))
    refine (hn.1.norm.mul_const V).mono' hMeas.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hV _) (norm_nonneg _)
  have hOuter (g : X×Y→ℂ) (hg : Measurable g) {V : ℝ}
      (hV₀ : 0≤V) (hV : ∀ z,‖g z‖≤V) :
      Integrable (fun x ↦ ∫ y,w n y*g (r n x,p n y) ∂ν n) (μ n) := by
    have hMeas := (measurable_crossoverSource_movingSlice (ν n) (p n) (hp n) (w n) (hw n) g hg).comp (hr n)
    refine (integrable_const (V*C)).mono' hMeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    refine (norm_integral_le_of_norm_le (hn.1.norm.const_mul V) (.of_forall fun y ↦ ?_)).trans ?_
    · rw [norm_mul,mul_comm V]
      exact mul_le_mul_of_nonneg_left (hV _) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hn.2 hV₀
  rw [← integral_add (hOuter (E n) (hE n) (by positivity) (hEB n))
    (hOuter f f.continuous.measurable (norm_nonneg _) f.norm_coe_le_norm)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change (∫ y,w n y*E n (r n x,p n y) ∂ν n)+(∫ y,w n y*f (r n x,p n y) ∂ν n)=
      ∫ y,w n y*F n (r n x,p n y) ∂ν n
    rw [← integral_add (hInner (E n) (hE n) (hEB n) _) (hInner f f.continuous.measurable f.norm_coe_le_norm _)]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      change w n y*E n (r n x,p n y)+w n y*f (r n x,p n y)=w n y*F n (r n x,p n y)
      rw [← mul_add]
      simp only [E,sub_add_cancel]

end NHBandPoisson
