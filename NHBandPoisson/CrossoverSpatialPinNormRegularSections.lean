module

public import NHBandPoisson.CrossoverSpatialPinNormSections

/-! Absolute norm sections in the exact units of the full, strict,
and regular spatial mass estimates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×(I[k]×C[k,l])

theorem crossoverSpatialPinNormMeasure_apply_radialAngular (k l W : ℕ) (hW : 0<W)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set X[k,l]) (C₀ : Set C[k,l])
    (hS : MeasurableSet S) (hC : MeasurableSet C₀) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F[k]) := (ε:ℂ)*ξ i
    crossoverSpatialPinNormMeasure k l W ξ a (S×ˢ((univ : Set I[k])×ˢC₀)) =
      ∫⁻ x in S,crossoverSpatialPhysicalStrictPinMassOn k l W x (crossoverSpatialPhysicalComplement x)
        z a ε C₀ ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  intro ε z
  have hB : MeasurableSet {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈C₀} :=
    hS.prod (MeasurableSet.univ.prod hC)
  change crossoverSpatialPinNormMeasure k l W ξ a {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈C₀}= _
  rw [crossoverSpatialPinNormMeasure_apply_sections k l W ξ a S (fun _ ↦ univ) (fun _ ↦ C₀) hS hB]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro x
  exact (crossoverSpatialPhysicalStrictPinMassOn_eq_microscopic k l W hW x
    (crossoverSpatialPhysicalComplement x) ξ a C₀).symm

set_option maxHeartbeats 3000000 in
theorem lintegral_crossoverSpatialPinCoordinateWeight_regular (k l W : ℕ)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ) (r q : ℝ) (x : X[k,l]) (u : I[k]) :
    (∫⁻ p in crossoverSpatialRegularRadialAngularDomain k l r q,ENNReal.ofReal
      ‖crossoverSpatialPinCoordinateWeight k l W ξ a (x,u,p)‖
      ∂crossoverSpatialFullRadialAngularMeasure k l W) =
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x (crossoverSpatialPhysicalComplement x)
          ξ (schurFlagUpperOfSpectral ξ u) a R Y‖) r q := by
  let f (p : (J[l]→M[k])×(J[l]→G[k])) :=
    crossoverSpatialPhysicalPinWeight W x (crossoverSpatialPhysicalComplement x)
      ξ (schurFlagUpperOfSpectral ξ u) a p.1 p.2
  let E := (X[k,l]×M[k])×((J[l]→M[k])×(J[l]→G[k]))
  let P₀ (z : E) := crossoverSpatialPhysicalPinWeight W z.1.1 (crossoverSpatialPhysicalComplement x)
    ξ z.1.2 a z.2.1 z.2.2
  have hP₀ : Measurable P₀ := measurable_crossoverSpatialPhysicalPinWeight (k:=k) (l:=l) W
    (fun _ ↦ crossoverSpatialPhysicalComplement x) measurable_const ξ a
  let D₀ (z : (J[l]→M[k])×(J[l]→G[k])) : E := ((x,schurFlagUpperOfSpectral ξ u),z)
  have hD₀ : Measurable D₀ := measurable_const.prodMk measurable_id
  have hf : Measurable f := by
    change Measurable (P₀ ∘ D₀)
    exact hP₀.comp hD₀
  let g (R : J[l]→M[k]) (Y : J[l]→G[k]) := ENNReal.ofReal ‖f (R,Y)‖
  have hg : Measurable (Function.uncurry g) := hf.norm.ennreal_ofReal
  have h := lintegral_crossoverSpatialRegularRadialAngularDomain k l W r q g hg
  change (∫⁻ p in crossoverSpatialRegularRadialAngularDomain k l r q,g
    (crossoverSpatialRadialRead k l p.1) p.2 ∂crossoverSpatialFullRadialAngularMeasure k l W) =
    crossoverSpatialRegularRadialAngularLIntegral k l W g r q at h
  unfold crossoverSpatialPinCoordinateWeight crossoverSpatialMicroscopicPinCoordinateWeight
  exact h

theorem crossoverSpatialPinNormMeasure_apply_regular (k l W : ℕ) (hW : 0<W)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set X[k,l]) (hS : MeasurableSet S) (r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F[k]) := (ε:ℂ)*ξ i
    let C₀ := crossoverSpatialRegularRadialAngularDomain k l r q
    crossoverSpatialPinNormMeasure k l W ξ a (S×ˢ((univ : Set I[k])×ˢC₀)) =
      ∫⁻ x in S,crossoverSpatialPhysicalRegularStrictMass k l W x (crossoverSpatialPhysicalComplement x)
        z a ε r q 0 ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  intro ε z C₀
  have hB : MeasurableSet {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈C₀} :=
    hS.prod (MeasurableSet.univ.prod (measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q))
  change crossoverSpatialPinNormMeasure k l W ξ a {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈C₀}= _
  rw [crossoverSpatialPinNormMeasure_apply_sections k l W ξ a S (fun _ ↦ univ) (fun _ ↦ C₀) hS hB]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro x
  rw [crossoverSpatialPhysicalRegularStrictMass_eq_microscopic _ _ _ hW]
  simp only [ofPred_true,Measure.restrict_univ,mul_nonneg (Nat.cast_nonneg W) (ginibreRingPhysicalSchurCost_nonneg _ _)]
  dsimp only [C₀]
  simp_rw [lintegral_crossoverSpatialPinCoordinateWeight_regular]

theorem crossoverSpatialPinNormMeasure_regular_strict_tail_le (k l W : ℕ) (hW : 0<W)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set X[k,l]) (hS : MeasurableSet S) (r q : ℝ)
    {H K : ℝ} (hH : 0<H) (hK : 0≤K)
    (hHeight : ∀ x∈S,∀ i,max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F[k]) := (ε:ℂ)*ξ i
    let C₀ := crossoverSpatialRegularRadialAngularDomain k l r q
    let B := (Metric.closedBall (0 : I[k]) K)ᶜ
    let s := (K/(Real.sqrt (k+1:ℝ)*H^2))^2
    crossoverSpatialPinNormMeasure k l W ξ a (S×ˢ(B×ˢC₀)) ≤
      ∫⁻ x in S,crossoverSpatialPhysicalRegularStrictMass k l W x (crossoverSpatialPhysicalComplement x)
        z a ε r q s ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  intro ε z C₀ B s
  have hB : MeasurableSet {p : Ω[k,l] | p.1∈S ∧ p.2.1∈B ∧ p.2.2∈C₀} :=
    hS.prod (Metric.isClosed_closedBall.measurableSet.compl.prod
      (measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q))
  change crossoverSpatialPinNormMeasure k l W ξ a {p : Ω[k,l] | p.1∈S ∧ p.2.1∈B ∧ p.2.2∈C₀}≤ _
  rw [crossoverSpatialPinNormMeasure_apply_sections k l W ξ a S (fun _ ↦ B) (fun _ ↦ C₀) hS hB]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hS (μ:=ginibreFrameNormalizedTrueTangentMeasure k l W 0)] with x hx
  dsimp only [C₀]
  simp_rw [lintegral_crossoverSpatialPinCoordinateWeight_regular]
  exact crossoverSpatialPhysicalRegularStrictMass_bounds_microscopic_tail
    k l W hW x hH hK (hHeight x hx) (crossoverSpatialPhysicalComplement x) ξ a r q

end NHBandPoisson
