module

public import NHBandPoisson.CrossoverCompactBridgeSchedule
public import NHBandPoisson.CrossoverCompactBridgeTwoMarginals
public import NHBandPoisson.ObservationTotalVariationLimit

/-! The endpoint of the free compact walk has the heat law at the sum
of its step times, with total variation continuity at positive times. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem tendsto_tvDist_ginibreSpectralHeatStep_of_time (k : ℕ)
    {T : ℝ} (hT : 0<T) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (h : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n ↦ tvDist ((H[k]).withDensity (ginibreSpectralHeatKernel k (t n)))
      ((H[k]).withDensity (ginibreSpectralHeatKernel k T))) atTop (𝓝 0) := by
  have hMass (a : ℝ) (ha : 0<a) : (∫⁻ u,ginibreSpectralHeatKernel k a u ∂H[k])=1 := by
    let : IsProbabilityMeasure ((H[k]).withDensity (ginibreSpectralHeatKernel k a)) :=
      isProbabilityMeasure_ginibreSpectralHeatStep k a ha
    have h := measure_univ (μ:=(H[k]).withDensity (ginibreSpectralHeatKernel k a))
    rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one H[k] _ _
    (fun n ↦ measurable_ginibreSpectralHeatKernel k (t n)) (measurable_ginibreSpectralHeatKernel k T)
    (fun n ↦ hMass (t n) (ht n)) (hMass T hT)
    (ae_of_all _ fun v ↦ tendsto_ginibreSpectralHeatKernel_of_time k v hT h)

theorem tendsto_probabilityMeasure_crossoverCompactFreeHeatEndpoint (k : ℕ)
    {T : ℝ} (hT : 0<T) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (L : ℕ→ℕ) (hL : ∀ᶠ n in atTop,0<L n)
    (hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T)) :
    let η n : Measure (G[k]) := (H[k]).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G[k]) := ⟨
      Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    let B : ProbabilityMeasure (G[k]) :=
      ⟨(H[k]).withDensity (ginibreSpectralHeatKernel k T),isProbabilityMeasure_ginibreSpectralHeatStep k T hT⟩
    Tendsto (fun n ↦ (ν n).map ginibreOrderedFinProduct) atTop (𝓝 B) := by
  intro η ν B
  let : PseudoMetricSpace G[k] := PseudoMetricSpace.induced (fun u : G[k] ↦ u.val)
    (inferInstanceAs (PseudoMetricSpace (Fin k→Fin k→ℂ)))
  let a n := if 0<L n then (L n:ℝ)*t n else T
  have ha (n : ℕ) : 0<a n := by
    by_cases hn : 0<L n
    · simpa only [a,ite_eq_left hn] using mul_pos (Nat.cast_pos.mpr hn) (ht n)
    · simpa only [a,ite_eq_right hn] using hT
  have hA : Tendsto a atTop (𝓝 T) := by
    refine hTime.congr' ?_
    filter_upwards [hL] with n hn
    exact (ite_eq_left hn).symm
  let P n : ProbabilityMeasure (G[k]) :=
    ⟨(H[k]).withDensity (ginibreSpectralHeatKernel k (a n)),isProbabilityMeasure_ginibreSpectralHeatStep k (a n) (ha n)⟩
  have hP : Tendsto P atTop (𝓝 B) := by
    have hTV := tendsto_tvDist_ginibreSpectralHeatStep_of_time k hT a ha hA
    have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P (fun _ ↦ B) (fun _ ↦ id)
      (fun _ ↦ measurable_id) hTV (tendsto_const_nhds (x:=B.map id))
    have hId (P : ProbabilityMeasure (G[k])) : P.map id=P :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hId] using h
  refine hP.congr' ?_
  filter_upwards [hL] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change (H[k]).withDensity (ginibreSpectralHeatKernel k (a n)) =
    (Measure.pi (fun _ : Fin (L n) ↦ η n)).map ginibreOrderedFinProduct
  have hEq : a n=(L n:ℝ)*t n := ite_eq_left hn
  rw [hEq]
  have hProd (m : ℕ) (hm : 0<m) :
      (Measure.pi (fun _ : Fin m ↦ η n)).map ginibreOrderedFinProduct =
        (H[k]).withDensity (ginibreSpectralHeatKernel k ((m:ℝ)*t n)) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa only [η,Nat.cast_succ] using map_ginibreSpectralHeatStep_orderedProduct k j (ht n)
  exact (hProd (L n) hn).symm

end NHBandPoisson
