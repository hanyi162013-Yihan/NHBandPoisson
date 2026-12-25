module

public import NHBandPoisson.CrossoverBulkRetainedCanonicalIntegral
public import NHBandPoisson.CrossoverBulkRetainedClipMeasure

/-! The exact retained bulk integral is the canonical orbital
integral against the hard radial and angular reference measures. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "I" => FlagLowerEntry (k+1)→ℂ
local notation "V" => J×(F×F)→ℝ
local notation "R" => J→M
local notation "Y" => J→G
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E" => R×(Y×C)

set_option maxHeartbeats 6500000 in
theorem integral_crossoverBulkRetainedRawSchur_eq_orbital
    (Z : Y→V) (b : ℝ) {W : ℝ} (hW : 0<W) (hL : 3≤l+1)
    (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (μ : Measure R) (ν : Measure Y) (κ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite κ] (r h : ℝ) :
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let g (p : R) := Real.exp (crossoverBulkShiftedScalarFirstTrace a p).re
    let N := H.prod ((μ.withDensity (ENNReal.ofReal ∘ g)).prod (ν.prod κ))
    let P := H.prod ((μ.restrict (ginibreScalarWishartTube r)).prod
      ((ν.restrict (crossoverRetainedAngularChart h)).prod κ))
    let Cut (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y ↦ u) Z b
    let z (i : F) := a+(((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ):ℂ)*d i
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm
    let γ (y : Y) := crossoverCompactDecodedChartIncrements (Z y)
    let y (p : G×E) := ginibreClosedHeightReadout p.1 (γ p.2.2.1)
    let G₀ (p : G×E) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y ↦ p.1) Z a
    let f (z : I×(G×E)) :=
      crossoverBulkRawSchurMark Z b W a d (schurFlagUpperOfSpectral d z.1) id z.2
    let AU (p : G×E) := Complex.exp (crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ p.1*ginibreGroupIntervalProduct (γ p.2.2.1) 0 i.val))
    let v (p : G×E) := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
      (ginibreCyclicCoordinateMatrix (Z p.2.2.1))).im
    (∀ᵐ p : G×E ∂N,p.2∈Cut p.1 → p.2.1∈ginibreScalarWishartTube r ∧ p.2.2.1∈crossoverRetainedAngularChart h) →
    (∀ᵐ p : G×E ∂P,(∀ i,(p.2.1 i).IsHermitian) ∧
      (p.2∈Cut p.1 → IsUnit (G₀ p z p.2) ∧ IsUnit (G₀ p (fun _ ↦ a) p.2))) →
    Integrable f (η.prod N) →
    (∫ p,f p ∂η.prod N)=
      ∫ p,(if p.2∈Cut p.1 then v p*AU p*ginibreCanonicalShiftedSchurIntegral a z W (x p.2.2.2) p.2.1 (y p)
          else 0) ∂P := by
  intro H η g N P Cut z x γ y G₀ f AU v hOn hGood hf
  let f₁ (p : G×E) := ∫ s,f (s,p) ∂η
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  let : SFinite (μ.withDensity (ENNReal.ofReal ∘ g)) := Measure.withDensity.instSFinite
  let : SFinite N := inferInstanceAs (SFinite (H.prod ((μ.withDensity (ENNReal.ofReal ∘ g)).prod (ν.prod κ))))
  have hFub : (∫ p,f p ∂η.prod N)=∫ p,f₁ p ∂N := integral_prod_symm _ hf
  have hg : Measurable g := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l) a)).exp)
  have hSupport (p : G×E) (hp : p.2∉Cut p.1) : f₁ p=0 := by
    have h0 (s : I) : f (s,p)=0 := by
      unfold f crossoverBulkRawSchurMark
      dsimp only
      rw [indicator_of_notMem hp,mul_zero]
    simp only [f₁,h0,integral_zero]
  have hTilt : (∫ p,f₁ p ∂N)=∫ p,(g p.2.1:ℂ)*f₁ p ∂P :=
    integral_retained_schur_restrict_tilt H μ ν κ hg (fun _ ↦ Real.exp_nonneg _)
      (measurableSet_ginibreScalarWishartTube r) (measurableSet_crossoverRetainedAngularChart h)
      f₁ (hOn.mono fun p hp h₀ ↦ hp (by by_contra h; exact h₀ (hSupport p h)))
  rw [hFub,hTilt]
  apply integral_congr_ae
  filter_upwards [hGood] with p hp
  exact integral_crossoverBulkRawSchurMark_id_eq_canonical Z b hW hL a ha d hd p.1 p.2 hp.1 hp.2

end NHBandPoisson
