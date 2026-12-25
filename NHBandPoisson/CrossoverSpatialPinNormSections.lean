module

public import NHBandPoisson.CrossoverSpatialPinIntegrability
public import NHBandPoisson.CrossoverSpatialMicroscopicStrictTail
public import NHBandPoisson.CrossoverSpatialMicroscopicEnergyTail

/-! The absolute microscopic pin measure and the underlying strict and
radial-angular sections used by the finite tail bounds. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×(I[k]×C[k,l])

def crossoverSpatialPinNormMeasure (k l W : ℕ) (ξ : F[k]→ℂ) (a : J[l]→ℂ) : Measure Ω[k,l] :=
  (crossoverSpatialPinProductMeasure k l W).withDensity
    (fun p ↦ ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p‖)

theorem crossoverSpatialPinNormMeasure_apply_sections (k l W : ℕ) (ξ : F[k]→ℂ) (a : J[l]→ℂ)
    (X₀ : Set X[k,l]) (Su : X[k,l]→Set I[k]) (Sc : X[k,l]→Set C[k,l])
    (hX : MeasurableSet X₀)
    (hB : MeasurableSet {p : Ω[k,l] | p.1∈X₀ ∧ p.2.1∈Su p.1 ∧ p.2.2∈Sc p.1}) :
    crossoverSpatialPinNormMeasure k l W ξ a {p : Ω[k,l] | p.1∈X₀ ∧ p.2.1∈Su p.1 ∧ p.2.2∈Sc p.1} =
      ∫⁻ x in X₀,(ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) *
        (∫⁻ u in Su x,∫⁻ p in Sc x,ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight
          k l W ξ a (x,u,p)‖ ∂crossoverSpatialFullRadialAngularMeasure k l W ∂(volume : Measure I[k]))
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  let B := {p : Ω[k,l] | p.1∈X₀ ∧ p.2.1∈Su p.1 ∧ p.2.2∈Sc p.1}
  let A (x : X[k,l]) := Su x ×ˢ Sc x
  let Q := ginibreFrameNormalizedTrueTangentMeasure k l W 0
  let c := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1))
  let η : Measure I[k] := c • volume
  let ν := crossoverSpatialFullRadialAngularMeasure k l W
  let f (p : Ω[k,l]) := ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k l W ξ a p‖
  let g (x : X[k,l]) := ∫⁻ u in Su x,∫⁻ p in Sc x,f (x,u,p) ∂ν
  have hf : Measurable f := (measurable_crossoverSpatialPinCoordinateWeight k l W ξ a).norm.ennreal_ofReal
  let : SFinite ν := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  let : SFinite η := by unfold η; infer_instance
  let : IsFiniteMeasure Q := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hProd : crossoverSpatialPinProductMeasure k l W = Q.prod (η.prod ν) := rfl
  unfold crossoverSpatialPinNormMeasure
  rw [withDensity_apply _ hB,← lintegral_indicator hB,hProd,lintegral_prod _ (hf.indicator hB).aemeasurable]
  rw [← lintegral_indicator hX]
  refine lintegral_congr fun x ↦ ?_
  change (∫⁻ z : I[k]×C[k,l],B.indicator f (x,z) ∂η.prod ν) = X₀.indicator (fun x ↦ c*g x) x
  by_cases hx : x∈X₀
  · rw [indicator_of_mem hx]
    have hA : MeasurableSet (A x) := by
      have h := hB.preimage (measurable_const.prodMk measurable_id :
        Measurable (fun z : I[k]×C[k,l] ↦ (x,z)))
      convert h using 1
      ext z
      simp only [A,mem_prod,mem_preimage,mem_ofPred_eq,hx,true_and]
    have he (z : I[k]×C[k,l]) : B.indicator f (x,z) = (A x).indicator (fun z ↦ f (x,z)) z := by
      by_cases hz : z∈A x
      · exact (indicator_of_mem (show (x,z)∈B from ⟨hx,hz.1,hz.2⟩) f).trans
          (indicator_of_mem hz (fun v ↦ f (x,v))).symm
      · rw [indicator_of_notMem hz,indicator_of_notMem (show (x,z)∉B from fun h ↦ hz ⟨h.2.1,h.2.2⟩)]
    simp_rw [he]
    have hF : Measurable (fun z : I[k]×C[k,l] ↦ f (x,z)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_indicator hA,← Measure.prod_restrict,lintegral_prod _ hF.aemeasurable]
    unfold η
    rw [Measure.restrict_smul,lintegral_smul_measure]
    rfl
  · rw [indicator_of_notMem hx]
    have he (z : I[k]×C[k,l]) : B.indicator f (x,z) = 0 :=
      indicator_of_notMem (fun h ↦ hx h.1) _
    simp_rw [he,lintegral_zero]

end NHBandPoisson
