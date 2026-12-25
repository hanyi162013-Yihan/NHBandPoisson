module

public import NHBandPoisson.CrossoverSpatialRegularPinDifferenceTails
public import NHBandPoisson.CrossoverSpatialStrictPinMassOn
public import NHBandPoisson.CrossoverSpatialMicroscopicPinCoordinates

/-! The exact full comparison splits into the intact comparison and
the absolute masses of the two sources on the exceptional sectors. -/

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

def crossoverSpatialMicroscopicPinMassOn (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
    ∫⁻ u, ∫⁻ p in S, ENNReal.ofReal ‖crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ a u p‖
      ∂crossoverSpatialFullRadialAngularMeasure k l W

def crossoverSpatialMicroscopicPinDifferenceMassOn (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
    ∫⁻ u, ∫⁻ p in S, ENNReal.ofReal
      ‖crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ a u p -
        crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ 0 u p‖
      ∂crossoverSpatialFullRadialAngularMeasure k l W

theorem measurable_crossoverSpatialMicroscopicPinMassOn (k l W : ℕ)
    (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) :
    Measurable (fun x ↦ crossoverSpatialMicroscopicPinMassOn k l W x (V x) ξ a S) := by
  let μ := crossoverSpatialFullRadialAngularMeasure k l W
  have : SFinite μ := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  have hf := (measurable_crossoverSpatialMicroscopicPinCoordinateWeight k l W V hV ξ a).norm.ennreal_ofReal
  exact measurable_const.mul ((hf.lintegral_prod_right' (ν:=μ.restrict S)).lintegral_prod_right')

theorem crossoverSpatialMicroscopicPinMassOn_univ (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    crossoverSpatialMicroscopicPinMassOn k l W x U ξ a univ =
      crossoverSpatialPhysicalFullStrictMass k l W x U z a ε := by
  intro ε z
  exact (crossoverSpatialPhysicalStrictPinMassOn_eq_microscopic k l W hW x U ξ a univ).symm.trans
    (crossoverSpatialPhysicalStrictPinMassOn_univ k l W x U z a ε)

theorem crossoverSpatialMicroscopicPinMassOn_defect (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    crossoverSpatialMicroscopicPinMassOn k l W x U ξ a (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ =
      crossoverSpatialPhysicalDefectStrictMass k l W x U z a ε r q 0 := by
  intro ε z
  exact (crossoverSpatialPhysicalStrictPinMassOn_eq_microscopic k l W hW x U ξ a _).symm.trans
    (crossoverSpatialPhysicalStrictPinMassOn_defect k l W x U z a ε r q)

set_option maxHeartbeats 5700000 in
theorem crossoverSpatialMicroscopicPinDifferenceMassOn_le_sum (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) :
    crossoverSpatialMicroscopicPinDifferenceMassOn k l W x U ξ a S ≤
      crossoverSpatialMicroscopicPinMassOn k l W x U ξ a S +
      crossoverSpatialMicroscopicPinMassOn k l W x U ξ 0 S := by
  let μ := (crossoverSpatialFullRadialAngularMeasure k l W).restrict S
  have : SFinite (crossoverSpatialFullRadialAngularMeasure k l W) := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  let f (p : (P[k] → ℂ) × C[k,l]) := crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ a p.1 p.2
  let g (p : (P[k] → ℂ) × C[k,l]) := crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ 0 p.1 p.2
  let F (p : (P[k] → ℂ) × C[k,l]) := ENNReal.ofReal ‖f p‖
  let G (p : (P[k] → ℂ) × C[k,l]) := ENNReal.ofReal ‖g p‖
  let read (p : (P[k] → ℂ) × C[k,l]) : (X[k,l] × (P[k] → ℂ)) × C[k,l] := ((x,p.1),p.2)
  have hRead : Measurable read := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hF : Measurable F := ((measurable_crossoverSpatialMicroscopicPinCoordinateWeight k l W
    (fun _ ↦ U) measurable_const ξ a).comp hRead).norm.ennreal_ofReal
  have hInt : Measurable (fun u ↦ ∫⁻ p, F (u,p) ∂μ) := hF.lintegral_prod_right'
  change _*(∫⁻ u, ∫⁻ p, ENNReal.ofReal ‖f (u,p)-g (u,p)‖ ∂μ) ≤
    _*(∫⁻ u, ∫⁻ p, F (u,p) ∂μ) + _*(∫⁻ u, ∫⁻ p, G (u,p) ∂μ)
  rw [← mul_add, ← lintegral_add_left hInt]
  apply mul_le_mul' le_rfl
  refine lintegral_mono fun u ↦ ?_
  have hFu : Measurable (fun p : C[k,l] ↦ F (u,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hFu]
  apply lintegral_mono
  intro p
  dsimp only [F,G]
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

set_option maxHeartbeats 5000000 in
theorem crossoverSpatialMicroscopicPinDifferenceMassOn_regular (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) :
    crossoverSpatialMicroscopicPinDifferenceMassOn k l W x U ξ a (crossoverSpatialRegularRadialAngularDomain k l r q) =
      crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x U ξ a r q := by
  unfold crossoverSpatialMicroscopicPinDifferenceMassOn crossoverSpatialPhysicalRegularPinDifferenceStrictMass
  congr 1
  apply lintegral_congr
  intro u
  let T := schurFlagUpperOfSpectral ξ u
  let F (p : (J[l] → M[k]) × (J[l] → U[k])) :=
    ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ T a p.1 p.2 -
      crossoverSpatialPhysicalPinWeight W x U ξ T 0 p.1 p.2‖
  let read (p : (J[l] → M[k]) × (J[l] → U[k])) : (X[k,l] × M[k]) × ((J[l] → M[k]) × (J[l] → U[k])) :=
    ((x,T),p)
  have hRead : Measurable read := measurable_const.prodMk measurable_id
  have h (source : J[l] → ℂ) := (measurable_crossoverSpatialPhysicalPinWeight W (fun _ : X[k,l] ↦ U)
    measurable_const ξ source).comp hRead
  have hF : Measurable F := ((h a).sub (h 0)).norm.ennreal_ofReal
  rw [crossoverSpatialPhysicalPinDifferenceMass_eq_regularLIntegral]
  exact lintegral_crossoverSpatialRegularRadialAngularDomain k l W r q (curry F) hF

set_option maxHeartbeats 6200000 in
theorem crossoverSpatialMicroscopicPinDifferenceMassOn_univ_eq (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (S : Set C[k,l]) (hS : MeasurableSet S) :
    crossoverSpatialMicroscopicPinDifferenceMassOn k l W x U ξ a univ =
      crossoverSpatialMicroscopicPinDifferenceMassOn k l W x U ξ a S +
      crossoverSpatialMicroscopicPinDifferenceMassOn k l W x U ξ a Sᶜ := by
  let μ := crossoverSpatialFullRadialAngularMeasure k l W
  have : SFinite μ := crossoverSpatialFullRadialAngularMeasure_sFinite k l W
  let D := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k]
  let f (p : (P[k] → ℂ) × C[k,l]) := ENNReal.ofReal
    ‖crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ a p.1 p.2 -
      crossoverSpatialMicroscopicPinCoordinateWeight k l W x U ξ 0 p.1 p.2‖
  let read (p : (P[k] → ℂ) × C[k,l]) : (X[k,l] × (P[k] → ℂ)) × C[k,l] := ((x,p.1),p.2)
  have hRead : Measurable read := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h (source : J[l] → ℂ) := (measurable_crossoverSpatialMicroscopicPinCoordinateWeight k l W
    (fun _ : X[k,l] ↦ U) measurable_const ξ source).comp hRead
  have hF : Measurable f := ((h a).sub (h 0)).norm.ennreal_ofReal
  have hInt : Measurable (fun u ↦ ∫⁻ p in S, f (u,p) ∂μ) := hF.lintegral_prod_right'
  have hSplit (u : P[k] → ℂ) : (∫⁻ p, f (u,p) ∂μ) =
      (∫⁻ p in S, f (u,p) ∂μ) + ∫⁻ p in Sᶜ, f (u,p) ∂μ :=
    (lintegral_add_compl (μ:=μ) (fun p ↦ f (u,p)) hS).symm
  change D*(∫⁻ u, ∫⁻ p in univ, f (u,p) ∂μ) =
    D*(∫⁻ u, ∫⁻ p in S, f (u,p) ∂μ) + D*(∫⁻ u, ∫⁻ p in Sᶜ, f (u,p) ∂μ)
  rw [Measure.restrict_univ]
  simp_rw [hSplit]
  rw [lintegral_add_left hInt, mul_add]

end NHBandPoisson
