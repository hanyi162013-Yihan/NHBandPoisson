module

public import NHBandPoisson.CrossoverBulkPhysicalRadialIntegrability
public import NHBandPoisson.CrossoverBulkScalarFactorDecoupling
public import NHBandPoisson.GinibreWishartQuadraticMoments

/-! In a likelihood-weighted scalar average, the actual first trace
produces exactly its Gaussian exponential-moment multiplier. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

set_option maxHeartbeats 7100000 in
theorem tendsto_integral_crossoverBulkScalarFactor_wishart_product
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (w : ∀ n,Ω n→ℂ) (F : ∀ n,((J[l n]→M)×Ω n)→ℂ) (c d : ℂ)
    (hw : ∀ n,Measurable (w n)) (hF : ∀ n,Measurable (F n))
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hW₂ : ∀ᶠ n in atTop,Integrable (fun z ↦ ‖w n z‖^2) (ν n) ∧
      (∫ z,‖w n z‖^2 ∂ν n)≤D)
    (hLim : Tendsto (fun n ↦ ∫ z,w n z ∂ν n) atTop (𝓝 d)) :
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    let c₀ := (k+1:ℝ)*(crossoverRankOneInfiniteFlatAugmentedInverse a₀ true true 0).re
    (∀ᶠ n in atTop,Integrable (fun z ↦ ‖F n z-c‖^4) ((μ n).prod (ν n)) ∧
      (∫ z,‖F n z-c‖^4 ∂(μ n).prod (ν n))≤B) →
    (∀ e>0,Tendsto (fun n ↦ ((μ n).prod (ν n)).real {z | e<‖F n z-c‖}) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ∫ z,((Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) z.1).re:ℝ):ℂ)*
      w n z.2*F n z ∂(μ n).prod (ν n)) atTop
      (𝓝 (c*(Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)*d)) := by
  intro μ c₀ hF₄ hProb
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1)))
  let g (n : ℕ) (S : J[l n]→M) := (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) S).re:ℂ)
  have hg n : Measurable (g n) := Complex.continuous_ofReal.measurable.comp
    ((Complex.measurable_re.comp (measurable_crossoverBulkShiftedScalarFirstTrace (a n))).exp)
  obtain ⟨hI,hG⟩ := eventually_integrable_and_tendsto_integral_exp_crossoverBulkShiftedScalarFirstTrace
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hAspect 2
  let K := Real.exp (τ*(k+1:ℝ)*(2*c₀)^2/2)+1
  have hK : 0≤K := by unfold K; positivity
  have hSq (n : ℕ) (S : J[l n]→M) : ‖g n S‖^2=Real.exp (2*(crossoverBulkShiftedScalarFirstTrace (a n) S).re) := by
    simp only [g,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_nat_mul,Nat.cast_ofNat]
  have hG₂ : ∀ᶠ n in atTop,Integrable (fun S ↦ ‖g n S‖^2) (μ n) ∧
      (∫ S,‖g n S‖^2 ∂μ n)≤K := by
    filter_upwards [hI,hG.eventually_le_const (show Real.exp (τ*(k+1:ℝ)*(2*c₀)^2/2)<K by unfold K; linarith)]
      with n hn hM
    simpa only [hSq] using And.intro hn hM
  have hDiff := tendsto_integral_sub_crossoverBulkScalarFactor_product μ ν g w F c hg hw hF
    hK hD hB hG₂ hW₂ hF₄ hProb
  have hReal := (eventually_integrable_and_tendsto_integral_exp_crossoverBulkShiftedScalarFirstTrace
    (k:=k) hδ hδ₁ a a₀ ha hA hBulk l W hl hW hAspect 1).2
  have hRad : Tendsto (fun n ↦ ∫ S,g n S ∂μ n) atTop (𝓝 (Real.exp (τ*(k+1:ℝ)*c₀^2/2):ℂ)) := by
    simp only [one_mul] at hReal
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hReal).congr fun n ↦ ?_
    exact (integral_complex_ofReal (μ:=μ n)).symm
  have hProd := (hRad.const_mul c).mul hLim
  have h := hDiff.add hProd
  simpa only [sub_add_cancel,zero_add] using h

end NHBandPoisson
