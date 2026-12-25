module

public import NHBandPoisson.CrossoverSpatialRegularPinDifferenceTails

/-! The regular absolute difference is controlled by the compact
comparison and the height and strict energy tails for both sources. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialPhysicalRegularPinDifferenceStrictMass_lintegral_le (k l W : ℕ)
    (hW : 0 < W) (V : X[k,l] → N[k,l]) (hV : Measurable V)
    (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r₀ r q : ℝ) {H b : ℝ} (hH : 0 < H) (hb : 0 ≤ b) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
    let S := (crossoverSpatialPositiveDefectDomain (k:=k) (l:=l) r₀)ᶜ
    let E := crossoverSpatialRetainedHeightDomain (k:=k) (l:=l) r₀ H
    let D := S \ E
    let s := (b/(Real.sqrt (k+1:ℝ)*H^2))^2
    (∫⁻ x in S, crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x
      (V x) ξ a r q ∂μ) ≤
    (∫⁻ x in E, crossoverSpatialPhysicalCompactPinDifferenceMass k l W b x (V x) ξ a r q ∂μ) +
    ((∫⁻ x in E, crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z a ε r q s ∂μ) +
      (∫⁻ x in E, crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z 0 ε r q s ∂μ)) +
    ((∫⁻ x in D, crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z a ε r q 0 ∂μ) +
      (∫⁻ x in D, crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z 0 ε r q 0 ∂μ)) := by
  intro ε z μ S E D s
  let d (x : X[k,l]) := crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x (V x) ξ a r q
  let c (x : X[k,l]) := crossoverSpatialPhysicalCompactPinDifferenceMass k l W b x (V x) ξ a r q
  let f (source : J[l] → ℂ) (s : ℝ) (x : X[k,l]) :=
    crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z source ε r q s
  have hf (source : J[l] → ℂ) (s : ℝ) : Measurable (f source s) :=
    measurable_crossoverSpatialPhysicalRegularStrictMass_microscopic hW V hV ξ source r q s
  have hc : Measurable c := by
    let T (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u
    have hT : Continuous T := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
    have hRead : Measurable (fun p : X[k,l] × (P[k] → ℂ) ↦ (p.1,T p.2)) :=
      measurable_fst.prodMk (hT.measurable.comp measurable_snd)
    exact measurable_const.mul (((measurable_crossoverSpatialPhysicalPinDifferenceMass W V hV ξ a r q).comp
      hRead).lintegral_prod_right' (ν:=volume.restrict (Metric.closedBall 0 b)))
  have hE : MeasurableSet E := measurableSet_crossoverSpatialRetainedHeightDomain r₀ H
  have hES : E ⊆ S := inter_subset_left
  have hSplit : (∫⁻ x in S, d x ∂μ) = (∫⁻ x in E, d x ∂μ) + (∫⁻ x in D, d x ∂μ) := by
    rw [← lintegral_add_compl d hE]
    · rw [Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl, inter_eq_left.mpr hES]
      rw [show Eᶜ ∩ S = D from inter_comm _ _]
  have hGood : (∫⁻ x in E, d x ∂μ) ≤ (∫⁻ x in E, c x ∂μ) +
      ((∫⁻ x in E, f a s x ∂μ) + (∫⁻ x in E, f 0 s x ∂μ)) := by
    rw [← lintegral_add_left (hf a s), ← lintegral_add_left hc]
    exact setLIntegral_mono' hE fun x hx ↦
      crossoverSpatialPhysicalRegularPinDifferenceStrictMass_le_compact_add_tail hW x (V x)
        ξ a r q hH hb hx.2
  have hBad : (∫⁻ x in D, d x ∂μ) ≤
      (∫⁻ x in D, f a 0 x ∂μ) + (∫⁻ x in D, f 0 0 x ∂μ) := by
    rw [← lintegral_add_left (hf a 0)]
    exact lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularPinDifferenceStrictMass_le_sum hW
      x (V x) ξ a r q
  exact hSplit.le.trans (add_le_add hGood hBad)

end NHBandPoisson
