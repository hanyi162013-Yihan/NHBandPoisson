module

public import NHBandPoisson.CrossoverSpatialPhysicalPinMeasurability
public import NHBandPoisson.CrossoverSpatialFullRadialAngularMeasure

/-! The microscopic weight is measurable on the physical Schur, radial and angular coordinates. -/

@[expose] public noncomputable section

open Function MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])

def crossoverSpatialMicroscopicPinCoordinateWeight (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (u : P[k] → ℂ) (p : C[k,l]) : ℂ :=
  crossoverSpatialPhysicalPinWeight W x U ξ (schurFlagUpperOfSpectral ξ u) a
    (crossoverSpatialRadialRead k l p.1) p.2

set_option maxHeartbeats 4800000 in
theorem measurable_crossoverSpatialMicroscopicPinCoordinateWeight (k l W : ℕ)
    (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    Measurable (fun p : (X[k,l] × (P[k] → ℂ)) × C[k,l] ↦
      crossoverSpatialMicroscopicPinCoordinateWeight k l W p.1.1 (V p.1.1) ξ a p.1.2 p.2) := by
  let S := (X[k,l] × (P[k] → ℂ)) × C[k,l]
  let T (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u
  let R := crossoverSpatialRadialRead k l
  let read (p : S) : (X[k,l] × M[k]) × ((J[l] → M[k]) × (J[l] → U[k])) :=
    ((p.1.1,T p.1.2),(R p.2.1,p.2.2))
  have hT : Continuous T := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hR : Continuous R := continuous_crossoverSpatialRadialRead k l
  have hRead : Measurable read := ((measurable_fst.comp measurable_fst).prodMk
    (hT.measurable.comp (measurable_snd.comp measurable_fst))).prodMk
      ((hR.measurable.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  let f (p : (X[k,l] × M[k]) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
    crossoverSpatialPhysicalPinWeight W p.1.1 (V p.1.1) ξ p.1.2 a p.2.1 p.2.2
  have hf : Measurable f := measurable_crossoverSpatialPhysicalPinWeight (k:=k) (l:=l) W V hV ξ a
  change Measurable (f ∘ read)
  exact hf.comp hRead

end NHBandPoisson
