module

public import NHBandPoisson.CrossoverBulkScalarFactorBoundedTests
public import NHBandPoisson.CrossoverBulkPhysicalRadialIntegrability

/-! After weighted replacement of the normalized determinant, the
independent Wishart exponential has the explicit Gaussian mass. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 5100000 in
theorem tendsto_integral_crossoverBulkScalarFactor_radial_weighted_tests
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    (hν : ∀ᶠ n in atTop,ν n univ≠⊤)
    (f : ∀ n,((J[l n]→M)×Ω n)→ℂ) (c : ℂ)
    (ψ : ∀ n,Ω n→ℂ) (hψ : ∀ n,Measurable (ψ n)) {P : ℝ}
    (hBound : ∀ n x,‖ψ n x‖≤P) (d : ℂ)
    (hTest : Tendsto (fun n ↦ ∫ z,ψ n z ∂ν n) atTop (𝓝 d)) :
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    let g (n : ℕ) (S : J[l n]→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) S).re)
    let μ' n := (μ n).withDensity (g n)
    let ρ n := (μ' n).prod (ν n)
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    (∀ᶠ n in atTop,Integrable (fun z ↦ f n z-c) (ρ n)) →
    Tendsto (fun n ↦ ∫ z,‖f n z-c‖ ∂ρ n) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ z,ψ n z.2*f n z ∂ρ n) atTop
      (𝓝 (c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*d)) := by
  intro μ g μ' ρ c₀ hInt hErr
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  have hM (n : ℕ) : μ' n univ=∫⁻ x,g n x ∂μ n := by rw [show μ' n=(μ n).withDensity (g n) from rfl,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  obtain ⟨hC,hMass⟩ := eventually_integrable_and_tendsto_integral_exp_crossoverBulkShiftedScalarFirstTrace
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hAspect 1
  have hFinite : ∀ᶠ n in atTop,μ' n univ≠⊤ := by
    filter_upwards [hC] with n hn
    rw [hM]
    have hI : Integrable (fun x ↦ Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re) (μ n) :=
      by simpa only [one_mul] using hn
    exact (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ Real.exp_nonneg _)).mp hI.hasFiniteIntegral |>.ne
  have hMass' : Tendsto (fun n ↦ (μ' n).real univ) atTop (𝓝 (Real.exp (τ*(k+1:ℝ)*c₀^2/2))) := by
    have h := tendsto_toReal_lintegral_exp_crossoverBulkShiftedScalarFirstTrace
      (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hAspect 1
    simp only [one_mul] at h
    exact h.congr fun n ↦ congrArg ENNReal.toReal (hM n).symm
  have hρ : ∀ᶠ n in atTop,(ρ n) univ≠⊤ ∧ Integrable (fun z ↦ f n z-c) (ρ n) := by
    filter_upwards [hFinite,hν,hInt] with n hm hn hh
    let : IsFiniteMeasure (μ' n) := ⟨lt_top_iff_ne_top.mpr hm⟩
    let : IsFiniteMeasure (ν n) := ⟨lt_top_iff_ne_top.mpr hn⟩
    exact ⟨measure_ne_top (ρ n) _,hh⟩
  let ψ' n (z : (J[l n]→M)×Ω n) := ψ n z.2
  have hDiff := tendsto_integral_sub_const_of_bounded_scalar_tests ρ f ψ' c
    (fun n ↦ (hψ n).comp measurable_snd) (fun n z ↦ hBound n z.2) hρ hErr
  have hSeparate : ∀ᶠ n in atTop,(∫ z,ψ' n z ∂ρ n)=
      ((μ' n).real univ:ℂ)*(∫ z,ψ n z ∂ν n) := by
    filter_upwards [hFinite,hν] with n hm hn
    let : IsFiniteMeasure (μ' n) := ⟨lt_top_iff_ne_top.mpr hm⟩
    let : IsFiniteMeasure (ν n) := ⟨lt_top_iff_ne_top.mpr hn⟩
    have h := integral_prod_mul (μ:=μ' n) (ν:=ν n) (fun _ ↦ (1:ℂ)) (ψ n)
    simpa only [one_mul,integral_const,Complex.real_smul, mul_one] using h
  have hScalar := (Complex.continuous_ofReal.continuousAt.tendsto.comp hMass').mul hTest
  have hV := hDiff.add ((hScalar.congr' (hSeparate.mono fun _ h ↦ h.symm)).const_mul c)
  simpa only [sub_add_cancel,zero_add,mul_assoc] using hV

end NHBandPoisson
