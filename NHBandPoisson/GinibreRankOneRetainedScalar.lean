module

public import NHBandPoisson.GinibreRankOneCanonicalScalar
public import NHBandPoisson.GinibreScalarReferenceChart

/-! The rank-one scalar reduction holds almost everywhere under the
retained positive, Wishart and absolute angular reference product. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)
local notation "R[" l "]" => J[l]→Matrix (Fin 1) (Fin 1) ℂ
local notation "U[" l "]" => J[l]→ComplexUnitary (Fin 1)
local notation "G" => ComplexUnitary (Fin 1)

set_option maxHeartbeats 5600000 in
theorem exists_ae_ginibreRankOneRetainedCanonical_eq_scalar
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ d : ℝ,0<d ∧ ∀ {l W : ℕ},3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (μ : Measure X[l]) (ω : Measure U[l]) [SFinite ω],
      ∀ {ε b r : ℝ},0≤ε → 0<b → r≤d →
      Real.sqrt (Fintype.card (GinibreHermitianComponent 1):ℝ)*ε≤d →
      ∀ (v : U[l]→ℝ) (ξ : U[l]→R[l]) (hξ : ∀ y i,(ξ y i).IsHermitian),
      (∀ y i,ginibreMatrixOperatorNorm (ξ y i)≤d) →
      let γ (y : U[l]) (i : J[l]) := ginibreHermitianExponential (ξ y i) (hξ y i)
      (∀ᵐ y ∂ω.restrict {y | ∀ i,ginibreAngularStepEnergy (y i)<b},ginibreOrderedFinProduct (γ y)=1) →
      let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
      let ν := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 1)).restrict (ginibreScalarWishartTube r)
      let m := (μ.restrict (ginibreFrameClippingBox ε)).prod (ν.prod (ω.withDensity w))
      ∀ a₀ : X[l]×R[l]×U[l]→G,
      let Y (x : X[l]×R[l]×U[l]) := ginibreClosedHeightReadout (a₀ x) (γ x.2.2)
      let z : Fin 1→ℂ := fun _ ↦ a
      ∀ᵐ x ∂m,ginibreCanonicalShiftedSchurIntegral a z W x.1 x.2.1 (Y x)=
        ginibreRingClosedScalarNormalized a z x.1 x.2.1 (Y x) := by
  obtain ⟨d,hd,H⟩ := exists_ginibreCanonicalShiftedSchurIntegral_rankOne_eq_on_chart hδ hδ'
  refine ⟨d,hd,?_⟩
  intro l W hL a ha μ ω _ ε b r hε hb hr hF v ξ hξ hAngle γ hClosure w ν m a₀ Y z
  have hChart := ae_ginibreScalarReference_chart (W:=W) μ ω hε hb hF v ξ hξ hAngle hClosure a₀
  let ν₀ := (Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 1)).restrict (ginibreScalarWishartTube d)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W 1) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self 1 W
  have hTube : ginibreScalarWishartTube (k:=0) (l:=l) r⊆ginibreScalarWishartTube d :=
    fun ⦃_⦄ hx i ↦ (hx i).trans hr
  have hν : ν≤ν₀ := Measure.restrict_mono hTube le_rfl
  have hM : m≤(μ.restrict (ginibreFrameClippingBox ε)).prod (ν₀.prod (ω.withDensity w)) :=
    Measure.prod_mono le_rfl (Measure.prod_mono hν le_rfl)
  filter_upwards [hChart.filter_mono (ae_mono hM)] with x hx
  exact H hL a ha W x.1 x.2.1 (ξ x.2.2) (Y x) hx.1 (hξ x.2.2) hx.2.1 hx.2.2.1

end NHBandPoisson
