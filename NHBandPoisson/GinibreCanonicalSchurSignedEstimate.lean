module

public import NHBandPoisson.GinibreCanonicalShiftedSchurIntegral
public import NHBandPoisson.GinibreDecodedIntegralTripleError

/-! The canonical shifted Schur determinant has an integrable signed
heat-bridge representation with a quantitative error. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "U" => (J→G)

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral ginibreClosedHeightReadout

set_option maxHeartbeats 1800000 in
theorem integrable_and_enorm_ginibreCanonicalShiftedSchurIntegral_sub_le
    (μ : Measure X) (ν : Measure R) (ω : Measure U)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ω]
    (b : ℝ) (v ψ : U→ℝ) (hv : Measurable v) (hψ : Measurable ψ)
    (γ : U→U) (hγ : Measurable γ)
    (a₀ : X×R→G) (ha₀ : Measurable a₀)
    (a : ℂ) (z : F→ℂ) (W : ℝ) (c : ℂ) {D : ℝ≥0∞} (hD : D≠⊤) :
    let m (u : U) := (ginibreAngularHeatCutoff b u:ℂ)*ginibreComplexAngularMultiplier (v u) (ψ u)
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
    let Y (p : (X×R)×U) := ginibreClosedHeightReadout (a₀ p.1) (γ p.2)
    let V (p : (X×R)×U) := ginibreCanonicalShiftedSchurIntegral a z W p.1.1 p.1.2 (Y p)
    Integrable m ω →
    (∫⁻ x : X×R×U,
      ‖ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1
        (ginibreClosedHeightReadout (a₀ (x.1,x.2.1)) (γ x.2.2))-c‖ₑ
        ∂μ.prod (ν.prod (ω.withDensity w)))≤D →
    Integrable (fun p : (X×R)×U ↦ m p.2*V p) ((μ.prod ν).prod ω) ∧
    (∫⁻ p : (X×R)×U,‖m p.2*V p‖ₑ ∂(μ.prod ν).prod ω)≤
      D+(μ.prod ν) Set.univ*‖c‖ₑ*(∫⁻ y,‖m y‖ₑ ∂ω) ∧
    ‖(∫ p : (X×R)×U,m p.2*V p ∂(μ.prod ν).prod ω)-((μ.prod ν).real Set.univ:ℂ)*c‖ₑ≤
      D+(μ.prod ν) Set.univ*‖c‖ₑ*(∫⁻ u,‖m u-1‖ₑ ∂ω) := by
  intro m w Y V hMI hErr
  have hm : Measurable m :=
    (Complex.measurable_ofReal.comp (continuous_ginibreAngularHeatCutoff b).measurable).mul
      (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hv).add
        ((Complex.measurable_ofReal.comp hψ).const_mul Complex.I)))
  have hw : ∀ u,w u=‖m u‖ₑ := fun u ↦ by
    rw [← ofReal_norm]
    exact (ofReal_norm_ginibreCutoffAngularMultiplier (ginibreAngularHeatCutoff b) v ψ u
      (ginibreAngularHeatCutoff_mem_Icc b u).1).symm
  let U₁ (x : X×R×U) : X×R := (x.1,x.2.1)
  let Y₁ (x : X×R×U) := ginibreClosedHeightReadout (a₀ (U₁ x)) (γ x.2.2)
  let T (x : X×R×U) : X×R×U := (x.1,x.2.1,Y₁ x)
  let Q (x : X×R×U) := ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1 (Y₁ x)
  have hU₁ : Measurable U₁ := measurable_fst.prodMk measurable_snd.fst
  have hY₁ : Measurable Y₁ := (measurable_ginibreClosedHeightReadout l).comp
    ((ha₀.comp hU₁).prodMk (hγ.comp measurable_snd.snd))
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.fst.prodMk hY₁)
  have hQ : Measurable Q := (measurable_ginibreCanonicalShiftedSchurIntegral a z W).comp hT
  have hρ : ω.withDensity w=ω.withDensity (fun u ↦ ‖m u‖ₑ) :=
    congrArg (Measure.withDensity ω) (funext hw)
  have hL : (∫⁻ p : X×R×U,‖Q p-c‖ₑ ∂μ.prod (ν.prod
      (ω.withDensity (fun u ↦ ‖m u‖ₑ))))≤D := by
    rw [← hρ]
    exact hErr
  exact integrable_and_enorm_ginibreDecodedIntegralTriple_sub_le μ ν ω m hm hMI Q hQ c hD hL

end NHBandPoisson
