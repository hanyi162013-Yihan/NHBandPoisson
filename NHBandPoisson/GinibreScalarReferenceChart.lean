module

public import NHBandPoisson.GinibreRingClosedScalarMoment
public import NHBandPoisson.GinibreWeightedAngularChart
public import NHBandPoisson.GinibreWishartMatrixConcentration

/-! The retained reference fields satisfy the scalar chart hypotheses
almost surely, including at every choice of the initial angular height. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

namespace NHBandPoisson

variable {k l W : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "J" => Fin (l+1)
local notation "F" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "R" => (J → M)
local notation "K" => (J → G)

def ginibreScalarWishartTube (d : ℝ) : Set R := {x | ∀ i, ‖x i-1‖≤d}

set_option maxHeartbeats 1600000 in
theorem measurableSet_ginibreScalarWishartTube (d : ℝ) : MeasurableSet (ginibreScalarWishartTube (k:=k) (l:=l) d) := by
  have h : ginibreScalarWishartTube (k:=k) (l:=l) d=⋂ i : J, {x : R | ‖x i-1‖≤d} := by
    ext x
    simp [ginibreScalarWishartTube]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun x : R ↦ x i-(1:M)) := (measurable_pi_apply i).sub_const _
  exact measurableSet_le hi.norm measurable_const

set_option maxHeartbeats 4200000 in
theorem ae_ginibreScalarReference_chart
    (μ : Measure F) (ω : Measure K)
    {ε τ d : ℝ} (hε : 0≤ε) (hτ : 0<τ)
    (hF : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*ε≤d)
    (u : K → ℝ) (ξ : K → R) (hξ : ∀ x i, (ξ x i).IsHermitian)
    (hAngle : ∀ x i, ginibreMatrixOperatorNorm (ξ x i)≤d)
    (hClosure : ∀ᵐ x ∂ω.restrict {x | ∀ i, ginibreAngularStepEnergy (x i)<τ},
      ginibreOrderedFinProduct (fun i ↦ ginibreHermitianExponential (ξ x i) (hξ x i))=1)
    (a : F×R×K → G) :
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
    let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff τ) u
    let m := (μ.restrict (ginibreFrameClippingBox ε)).prod
      ((ν.restrict (ginibreScalarWishartTube d)).prod (ω.withDensity w))
    let γ (x : K) (i : J) := ginibreHermitianExponential (ξ x i) (hξ x i)
    let Y (x : F×R×K) := ginibreClosedHeightReadout (a x) (γ x.2.2)
    let s (x : F×R×K) := ginibreHeatPrefixMaximum (γ x.2.2)
    ∀ᵐ x ∂m, (∀ i, (x.2.1 i).IsHermitian) ∧
      (∀ i, Y x (finRotate (l+1) i)=Y x i*γ x.2.2 i) ∧
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x.1 i)≤d ∧
        ‖x.2.1 i-1‖≤d ∧ ginibreMatrixOperatorNorm (ξ x.2.2 i)≤d) ∧
      (∀ i, ‖(Y x i).val-(Y x 0).val‖≤s x) := by
  intro ν w m γ Y s
  let μ₀ := μ.restrict (ginibreFrameClippingBox ε)
  let ν₀ := ν.restrict (ginibreScalarWishartTube d)
  let ω₀ := ω.withDensity w
  letI : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  have hNull : ∀ᵐ x ∂ω₀, ∀ a : G, ∀ i : J,
      ginibreClosedHeightReadout a (γ x) (finRotate (l+1) i)=
        ginibreClosedHeightReadout a (γ x) i*γ x i :=
    ae_ginibreAngularAbsoluteLikelihood_closed_height ω hτ u ξ hξ hClosure
  have hHerm : ∀ᵐ x ∂ν, ∀ i, (x i).IsHermitian := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact (measurePreserving_eval (μ:=fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1)) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian (W:ℝ) W (k+1))
  have hHerm₀ : ∀ᵐ x ∂ν₀, ∀ i, (x i).IsHermitian := hHerm.filter_mono (ae_mono Measure.restrict_le_self)
  have hFrame : ∀ᵐ x ∂μ₀, x∈ginibreFrameClippingBox ε := ae_restrict_mem (measurableSet_ginibreFrameClippingBox _)
  have hWishart : ∀ᵐ x ∂ν₀, x∈ginibreScalarWishartTube d := ae_restrict_mem (measurableSet_ginibreScalarWishartTube _)
  have hFst := Measure.quasiMeasurePreserving_fst (μ:=μ₀) (ν:=ν₀.prod ω₀)
  have hSnd := Measure.quasiMeasurePreserving_snd (μ:=μ₀) (ν:=ν₀.prod ω₀)
  have hMid := (Measure.quasiMeasurePreserving_fst (μ:=ν₀) (ν:=ω₀)).comp hSnd
  have hLast := (Measure.quasiMeasurePreserving_snd (μ:=ν₀) (ν:=ω₀)).comp hSnd
  filter_upwards [hFst.ae hFrame,hMid.ae hWishart,hMid.ae hHerm₀,hLast.ae hNull] with x hx hR hS hY
  refine ⟨hS,hY (a x),fun i ↦ ⟨(ginibreFrameCoordinateSize_le_clipping hε _ hx _).trans hF,hR i,hAngle _ _⟩,?_⟩
  exact fun i ↦ norm_ginibreClosedHeightReadout_sub_zero_le (a x) (γ x.2.2) i

end NHBandPoisson
