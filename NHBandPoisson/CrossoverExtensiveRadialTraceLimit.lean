module

public import NHBandPoisson.CrossoverRankOneFlatInverseLimit
public import NHBandPoisson.CrossoverWishartTraceLimit

/-! The actual flat inverse fixes the linear radial coefficient. After
Wishart integration it gives a scalar factor independent of both paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

def crossoverExtensiveRadialTraceCoefficient (k l : ℕ) (a : ℂ) : ℝ :=
  ((k:ℂ)*(ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ (.inl 0) (.inl 0)).re

def crossoverExtensiveRadialTraceLimitCoefficient (k : ℕ) (a : ℂ) : ℝ :=
  ((k:ℂ)*crossoverRankOneInfiniteFlatAugmentedInverse a true true 0).re

theorem tendsto_crossoverExtensiveRadialTraceCoefficient (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ crossoverExtensiveRadialTraceCoefficient k (l n) (a n)) atTop
      (𝓝 (crossoverExtensiveRadialTraceLimitCoefficient k a₀)) := by
  have h := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁
    a a₀ ha hA hBulk l hl (fun _ ↦ 0) true true 0
  have h' := Complex.continuous_re.continuousAt.tendsto.comp (h.const_mul (k:ℂ))
  simpa [Function.comp_def,crossoverExtensiveRadialTraceCoefficient,
    crossoverExtensiveRadialTraceLimitCoefficient,ginibreSiteEdgeLabel] using h'

theorem tendsto_integral_crossoverExtensiveRadialTrace_with_pathTest
    {Ω : ℕ→Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, SFinite (μ n)]
    (f : ∀ n, Ω n→ℂ) {z : ℂ}
    (hf : Tendsto (fun n ↦ ∫ x,f n x ∂μ n) atTop (𝓝 z))
    (k : ℕ) (hk : 0<k) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let c n := crossoverExtensiveRadialTraceCoefficient k (l n) (a n)
    let c₀ := crossoverExtensiveRadialTraceLimitCoefficient k a₀
    let ν n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n) (W n) k)
    Tendsto (fun n ↦ ∫ p, f n p.1*(Real.exp (c n*ginibreWishartFieldCenteredTrace p.2):ℂ)
      ∂(μ n).prod (ν n)) atTop (𝓝 (z*(Real.exp ((k:ℝ)*τ*c₀^2/2):ℂ))) := by
  intro c c₀ ν
  have hc := tendsto_crossoverExtensiveRadialTraceCoefficient k hδ hδ₁ a a₀ ha hA hBulk l hl
  have h := tendsto_integral_exp_ginibreWishartFieldCenteredTrace
    k hk W (fun n ↦ l n+1) hW hAspect c hc
  refine (hf.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h)).congr fun n ↦ ?_
  have hP : IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) k) :=
    (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw (W n) k)
      ((continuous_id.const_smul ((W n:ℝ)⁻¹)).measurable.aemeasurable)).mpr inferInstance
  have hν : IsProbabilityMeasure (ν n) := by dsimp only [ν]; infer_instance
  rw [integral_prod_mul (μ:=μ n) (ν:=ν n) (f n)
    (fun y ↦ (Real.exp (c n*ginibreWishartFieldCenteredTrace y):ℂ)),integral_complex_ofReal]
  rfl

end NHBandPoisson
