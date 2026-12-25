module

public import NHBandPoisson.GinibreClosedAngularHeatLikelihoodMeasure
public import NHBandPoisson.CrossoverCompactClosedAngularPressure
public import NHBandPoisson.CrossoverCenterAngularChartEnergy

/-! The absolute ordinary angular action at an interior bulk point is
the pushforward of the spectral heat bridge with its exact chart likelihood. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Ω[" k "," l "]" => J[l]→G[k]
local notation "V[" k "," l "]" => J[l]×(Fin k×Fin k)→ℝ

set_option maxHeartbeats 7100000 in
theorem exists_crossoverBulkAngularAbsoluteTransport (k : ℕ) (hk : 0<k)
    {qMax RMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hRMax : 0<RMax) :
    ∃ R>0,R≤RMax ∧ ∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax →
      ∀ (W : ℝ) {t ε : ℝ},0<t →
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β (1-β)
      let E := @ginibreProductExponential k J[l] _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=J[l]) R
      let μ := ginibreClosedHaarIncrementMeasure k l
      let ν := ginibreSpectralHeatBridge k t l
      ∀ (ζ : G[k]→M[k]) (Z : Ω[k,l]→V[k,l]),Measurable ζ → Measurable Z →
        (∀ u,(ζ u).IsHermitian) →
        (∀ u,ginibreAngularStepEnergy u<ε → ginibreMatrixExponential (Complex.I • ζ u)=u.val) →
        (∀ u i,‖ginibreCyclicCoordinateMatrix (Z u) i‖≤R/2) →
        (∀ u,T (Z u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) →
        (∀ u,ginibreCyclicIncrementTransfer p β (1-β) (ginibreCyclicCoordinateMatrix (Z u))=ζ ∘ u) →
      ∀ (cut : Ω[k,l]→ℝ),Continuous cut → (∀ u,0≤cut u) →
        (∀ u,(∃ i,ε≤ginibreAngularStepEnergy (u i))→cut u=0) →
        (∀ u,cut u≠0 → 0<crossoverCompactCyclicHaarJacobian q (Z u) ∧
          ∀ i,0<ginibreUnitaryHeatReal k t (u i)) →
      let D := crossoverCompactCyclicLinearJacobian k l q*(ginibreHeatGaussianPrefactor k t)^(l+1)
      let L (u : Ω[k,l]) := crossoverCompactChartLogAmplitude t W q (Z u) (ζ ∘ u) u
      ∃ f : Ω[k,l]→ℝ,Continuous f ∧ f.support⊆E '' S ∧
        (∀ v∈S,f (E v)=cut (E (T v))*Real.exp
          (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix v)).re) ∧
        μ.withDensity (fun u ↦ ENNReal.ofReal (f u))=
          (ginibreSpectralHeatKernel k ((l+1:ℝ)*t) 1*ENNReal.ofReal D⁻¹) •
            (ν.withDensity (ginibreAngularAbsoluteLikelihood cut L)).map (E ∘ Z) := by
  obtain ⟨R,hR,hRMax',h⟩ := exists_ginibreClosedAngularAbsoluteTransport k hk hq₀ hq₁ hRMax
  refine ⟨R,hR,hRMax',?_⟩
  intro l q hq W t ε ht p β T E S μ ν ζ Z hζ hZ hHerm hLog hSize hTr hTransfer cut hCut hCut₀ hZero hPos D L
  let ξ (u : Ω[k,l]) := ginibreCyclicCoordinateMatrix (Z u)
  have hξ : Measurable ξ := measurable_crossoverCenterAngularChartMatrix hZ
  have hEncode (u : Ω[k,l]) : ginibreCyclicCoordinateEncode (ξ u)=Z u :=
    ginibreCyclicCoordinateEncode_matrix (Z u)
  obtain ⟨f,hf,hfS,hAt,_,hMap⟩ := h l q hq ε ζ hHerm hLog ξ hξ
    (fun u i ↦ ⟨isHermitian_ginibreCyclicCoordinateMatrix (Z u) i,hSize u i⟩) hTransfer W cut hCut hCut₀ hZero
  refine ⟨f,hf,hfS,hAt,?_⟩
  let A (u : Ω[k,l]) := ginibreCyclicOrdinaryAngularAction p W q (ξ u)
  let J (u : Ω[k,l]) := crossoverCompactCyclicHaarJacobian q (Z u)
  have hLogMeas : Measurable L := measurable_crossoverCompactChartLogAmplitude_comp
    t W q Z (fun u ↦ ζ ∘ u) id hZ (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
    measurable_id hTr
  have hHeat := ginibreClosedHaarAbsoluteAngular_eq_spectralHeatLikelihood ht
    (crossoverCompactCyclicLinearJacobian_pos (k:=k) (l:=l) hq.1 (hq.2.trans_lt hq₁))
    cut hCut.measurable A J (fun u ↦ ζ ∘ u)
    (fun u hu ↦ (hPos u hu).1) (fun u hu ↦ (hPos u hu).2)
    (by simpa only [L,crossoverCompactChartLogAmplitude_eq_heatRealError] using hLogMeas)
  simp only [hEncode] at hMap
  change (μ.withDensity (fun u ↦ ENNReal.ofReal (cut u*Real.exp (A u).re/J u))).map (E ∘ Z)=
    μ.withDensity (fun u ↦ ENNReal.ofReal (f u)) at hMap
  have hHeat' : μ.withDensity (fun u ↦ ENNReal.ofReal (cut u*Real.exp (A u).re/J u))=
      (ginibreSpectralHeatKernel k ((l+1:ℝ)*t) 1*ENNReal.ofReal D⁻¹) •
        ν.withDensity (ginibreAngularAbsoluteLikelihood cut L) := hHeat
  rw [← hMap,hHeat',Measure.map_smul _ (continuous_ginibreProductExponential.measurable.comp hZ).aemeasurable]

end NHBandPoisson
