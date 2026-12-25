module

public import NHBandPoisson.BarycenterRectangleCountComparison

/-! In a planar window of zero area every limiting marked count is zero. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal NNReal Classical

namespace NHBandPoisson

open FiniteBorelObservation

theorem tendstoUniformly_periodicBarycenterCount_of_zero_area
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hArea : volume.real B=0)
    {I : Type*} [Fintype I] (D : I→Set OrientedBarycenterPoint) (hD : ∀ i,MeasurableSet (D i)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    TendstoUniformly (fun n A ↦ ((matrixLaw (W n) (L n)).map
      (fun M i ↦ periodicBarycenterCount (s n) (z n) B (D i) M)).real A)
      (fun A ↦ ((boundedWindowBarycenterPoissonSampleLaw B hBb:Measure _).map
        (fun p i ↦ barycenterPoissonCount (D i) p)).real A) atTop := by
  intro s
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let ν := (boundedWindowBarycenterPositionLaw B hBb:Measure (ℂ×ℝ))
  let G (p : PoissonIIDSample (ℂ×ℝ)) (i : I) := barycenterPoissonCount (D i) p
  let σ := (volume : Measure ℂ).restrict B
  have hr : FinitePlanarPoisson.rate σ=0 := by
    apply NNReal.coe_injective
    change (σ univ).toReal=0
    rw [Measure.restrict_apply_univ]
    exact hArea
  have hQ : Q=poissonIIDLaw 0 ν := by
    change poissonIIDLaw (FinitePlanarPoisson.rate σ) ν=_
    rw [hr]
  have hGa : G=ᵐ[Q] (fun _ ↦ (0:I→ℕ)) := by
    rw [hQ]
    filter_upwards [ae_poissonIIDLaw_zero_count ν] with p hp
    funext i
    have hEmpty : (Finset.univ:Finset (Bool×Fin p.1))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j _
      exact Nat.not_lt_zero _ (j.2.isLt.trans_le hp.le)
    change atomCount (Finset.univ:Finset (Bool×Fin p.1)) (fun j ↦ (j.1,p.2 j.2.val)) (D i)=0
    simp [hEmpty,atomCount]
  have hMap : Q.map G=Measure.dirac (0:I→ℕ) := by
    rw [Measure.map_congr hGa,Measure.map_const,measure_univ,one_smul]
  have hObs := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  rw [hArea] at hObs
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  filter_upwards [(tendsto_order.mp hObs).2 η hη] with n hn A
  let M := matrixLaw (W n) (L n)
  let C (a : BandMatrix (W n) (L n)) (i : I) := periodicBarycenterCount (s n) (z n) B (D i) a
  have hC : Measurable C := Measurable.of_eval fun i ↦ measurable_periodicBarycenterCount _ _ hB (hD i)
  have hBound := abs_measureReal_map_sub_le_of_agree_outside M hC
    (measurable_const (a:=(0:I→ℕ))) (MeasurableSet.of_discrete (s:=A))
    (B:={a | scaledBandWindowCount (s n) (z n) B a≠0}) (by
      intro a ha
      have ha₀ : scaledBandWindowCount (s n) (z n) B a=0 := not_not.mp ha
      funext i
      unfold C periodicBarycenterCount atomCount
      have hEmpty : (Finset.univ.filter (fun j ↦ (periodicBarycenterAtoms (s n) (z n) a j).2.1∈B))=∅ :=
        Finset.filter_eq_empty_iff.mpr (fun j _ ↦ periodicBarycenterAtoms_avoid (s n) (z n) a ha₀ j)
      simp [hEmpty])
  rw [Measure.map_const,measure_univ,one_smul] at hBound
  change dist ((Q.map G).real A) ((M.map C).real A)<η
  rw [hMap,dist_comm,Real.dist_eq]
  exact (hBound.trans (measureReal_scaledBandWindowCount_nonzero_le_mean M (s n) (z n) hB)).trans_lt hn

end NHBandPoisson
