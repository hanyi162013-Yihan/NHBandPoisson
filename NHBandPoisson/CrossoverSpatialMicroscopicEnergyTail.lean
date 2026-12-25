module

public import NHBandPoisson.CrossoverSpatialFullRadialAngularMeasure
public import NHBandPoisson.CrossoverSpatialMicroscopicStrictMass
public import NHBandPoisson.CrossoverSpatialMicroscopicPinCoordinates
public import NHBandPoisson.CrossoverSpatialAngularRegularHaar

/-! The physical energy tail controls the restriction of the
microscopic pin to a large combined frame and angular energy. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Topology BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Y[" k "," l "]" => (J[l]→G[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Y[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "N[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialMicroscopicEnergy (k l : ℕ) (eA eP : ℝ) (x : X[k,l]) (Y : Y[k,l]) : ℝ :=
  eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)+
    eA*∑ i, ginibreRingAngularGap Y i

theorem measurable_crossoverSpatialMicroscopicEnergy_fixedFrame (k l : ℕ)
    (eA eP : ℝ) (x : X[k,l]) :
    Measurable (crossoverSpatialMicroscopicEnergy k l eA eP x) := by
  let f (Y : Y[k,l]) := ∑ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)
  have hf : Measurable f := Finset.measurable_sum _ (fun i _ ↦
    measurable_ginibreAngularStepEnergy.comp ((measurable_pi_apply i).comp measurable_ginibreCyclicHeightIncrements))
  unfold crossoverSpatialMicroscopicEnergy
  simp_rw [sum_ginibreRingAngularGap_eq_twice_totalStepEnergy,ginibreTotalStepEnergy]
  exact measurable_const.add ((hf.const_mul 2).const_mul eA)

set_option maxHeartbeats 9500000 in
theorem crossoverSpatialPhysicalRegularStrictMass_on_energyTail_eq_microscopic (k l W : ℕ)
    (hW : 0<W) (x : X[k,l]) (U : N[k,l]) (ξ : F[k]→ℂ) (a : J[l]→ℂ) (r q eA eP b : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let B := {p : C[k,l] | b≤crossoverSpatialMicroscopicEnergy k l eA eP x p.2}
    let S := crossoverSpatialRegularRadialAngularDomain k l r q
    let μ := crossoverSpatialFullRadialAngularMeasure k l W
    crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x U z a ε r q 0 eA eP b =
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) *
        ∫⁻ u : I[k],∫⁻ p in S∩B,ENNReal.ofReal ‖crossoverSpatialMicroscopicPinCoordinateWeight
          k l W x U ξ a u p‖ ∂μ := by
  intro ε z B S μ
  let E := {Y : Y[k,l] | b≤crossoverSpatialMicroscopicEnergy k l eA eP x Y}
  let g := E.indicator (fun _ ↦ (1:ℂ))
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (measurable_crossoverSpatialMicroscopicEnergy_fixedFrame k l eA eP x)
  have hg : Measurable g := measurable_const.indicator hE
  have h := crossoverSpatialPhysicalRegularStrictMass_weighted_eq_microscopic k l W hW x U ξ a r q 0 g hg
  let D := {u : I[k] | 0≤(W:ℝ)*ginibreRingPhysicalSchurCost x
    ((ε:ℂ) • schurFlagUpperOfSpectral ξ u)}
  have hRaw : crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x U z a ε r q 0 eA eP b =
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) *
        ∫⁻ u in D,crossoverSpatialRegularRadialAngularLIntegral k l W
          (fun R Y ↦ ENNReal.ofReal ‖g Y*crossoverSpatialPhysicalPinWeight W x U ξ
            (schurFlagUpperOfSpectral ξ u) a R Y‖) r q := by
    convert h using 1
    unfold crossoverSpatialPhysicalRegularStrictMass_on_energyTail
    dsimp only
    refine congrArg (fun a : ℝ≥0∞ ↦ (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi)) ^
      Fintype.card (FlagLowerEntry (k+1))*a) ?_
    apply lintegral_congr
    intro u
    congr 2
    funext R Y
    by_cases hy : Y∈E
    · rw [ite_eq_left (show b≤eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)+
          eA*∑ i,ginibreRingAngularGap Y i from hy), show g Y=1 from indicator_of_mem hy _,one_mul]
    · rw [ite_eq_right (show ¬ b≤eP*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)+
          eA*∑ i,ginibreRingAngularGap Y i from hy), show g Y=0 from indicator_of_notMem hy _,zero_mul]
  rw [hRaw]
  have hZero (u : I[k]) :
      0≤(W:ℝ)*ginibreRingPhysicalSchurCost x ((ε:ℂ) • schurFlagUpperOfSpectral ξ u) :=
    mul_nonneg (Nat.cast_nonneg _) (ginibreRingPhysicalSchurCost_nonneg _ _)
  rw [show D=univ from eq_univ_of_forall hZero,Measure.restrict_univ]
  congr 1
  apply lintegral_congr
  intro u
  let f (v : (J[l]→M[k])×Y[k,l]) :=
    ENNReal.ofReal ‖g v.2*crossoverSpatialPhysicalPinWeight W x U ξ
      (schurFlagUpperOfSpectral ξ u) a v.1 v.2‖
  have hp := (measurable_crossoverSpatialPhysicalPinWeight W
    (fun _ : X[k,l] ↦ U) measurable_const ξ a).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun p : (J[l]→M[k])×Y[k,l] ↦ ((x,schurFlagUpperOfSpectral ξ u),p)))
  have hf : Measurable f := ((hg.comp measurable_snd).mul hp).norm.ennreal_ofReal
  change crossoverSpatialRegularRadialAngularLIntegral k l W (Function.curry f) r q = _
  rw [← lintegral_crossoverSpatialRegularRadialAngularDomain k l W r q (Function.curry f) hf]
  have hB : MeasurableSet B := hE.preimage measurable_snd
  rw [inter_comm S B,← Measure.restrict_restrict hB,← lintegral_indicator hB]
  refine lintegral_congr fun p ↦ ?_
  by_cases hpB : p∈B
  · rw [indicator_of_mem hpB]
    have hY : p.2∈E := hpB
    simp only [f,Function.curry_apply,g,indicator_of_mem hY,one_mul,
      crossoverSpatialMicroscopicPinCoordinateWeight]
  · rw [indicator_of_notMem hpB]
    have hY : p.2∉E := hpB
    simp only [f,Function.curry_apply,g,indicator_of_notMem hY,zero_mul,norm_zero,ENNReal.ofReal_zero]

end NHBandPoisson
