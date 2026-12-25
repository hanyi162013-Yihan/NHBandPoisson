module

public import NHBandPoisson.MarkedPoissonAnnulusRestriction
public import NHBandPoisson.FiniteObservationSums
public import NHBandPoisson.FiniteObservationVagueTopology

/-! Restricting the full-plane construction to any bounded Borel
spectral window gives the same finite Poisson sample law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Topology ENNReal NNReal Classical

namespace NHBandPoisson.MarkedPoissonSample

open PlanarPoissonWindow (support region measurableSet_region disjoint_ball_support
  pairwise_disjoint_region iUnion_region_eq_ball)
open FiniteBorelObservation

private theorem annulus_measure_eq_zero_of_subset_spectralBall (x : State) {k m : ℕ}
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D)
    (hSub : D⊆spectralBall k) (hkm : k≤m) :
    (MarkedPoissonAnnulus.configuration m (x m)).measure D=0 := by
  change ((MarkedPoissonAnnulus.atoms m (x m)).finiteMeasure:Measure OrientedBarycenterPoint) D=0
  unfold MarkedPoissonAnnulus.atoms
  rw [ofAtoms_measure_eq_atomCount _ _ hD]
  have hEmpty : (Finset.univ.filter (fun i : Bool×Fin (x m).1 ↦
      (i.1,(((x m).2 i.2.val).1.val,((x m).2 i.2.val).2))∈D))=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact Set.disjoint_left.mp (disjoint_ball_support k m hkm) (hSub hi) ((x m).2 i.2.val).1.property
  simp [atomCount,hEmpty]

theorem atoms_apply_eq_finsetSum_of_subset_spectralBall (x : State) (k : ℕ)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) (hSub : D⊆spectralBall k) :
    atoms x D=∑ m∈Finset.range k,(MarkedPoissonAnnulus.configuration m (x m)).measure D := by
  rw [atoms,Measure.sum_apply _ hD]
  apply tsum_eq_sum
  intro m hm
  exact annulus_measure_eq_zero_of_subset_spectralBall x hD hSub (by simpa using hm)

def windowObservationAt (k : ℕ) (B : Set ℂ) (x : State) : BarycenterObservation :=
  finiteSum (fun m : Finset.range k ↦ MarkedPoissonAnnulus.windowObservation B (x m.val))

theorem measurable_windowObservationAt (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (windowObservationAt k B) :=
  continuous_finiteSum.measurable.comp (Measurable.of_eval fun m ↦
    (MarkedPoissonAnnulus.measurable_windowObservation m.val hB).comp (measurable_pi_apply m.val))

theorem measure_windowObservationAt (x : State) {k : ℕ} {B : Set ℂ} (hB : MeasurableSet B)
    (hSub : B⊆ball (0:ℂ) k) :
    ((windowObservationAt k B x).finiteMeasure:Measure OrientedBarycenterPoint)=
      (atoms x).restrict ((fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B) := by
  let C := (fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B
  have hC : MeasurableSet C := (measurable_fst.comp measurable_snd) hB
  apply Measure.ext
  intro D hD
  have hSub' : D∩C⊆spectralBall k := fun _ hp ↦ hSub hp.2
  change (↑(∑ m : Finset.range k,(MarkedPoissonAnnulus.windowObservation B (x m.val)).finiteMeasure):
    Measure OrientedBarycenterPoint) D=(atoms x).restrict C D
  rw [Measure.restrict_apply hD,atoms_apply_eq_finsetSum_of_subset_spectralBall x k (hD.inter hC) hSub',
    FiniteMeasure.toMeasure_sum,Measure.finsetSum_apply,
    ← Finset.sum_coe_sort (Finset.range k) (fun m ↦ (MarkedPoissonAnnulus.configuration m (x m)).measure (D∩C))]
  apply Finset.sum_congr rfl
  intro m _
  rw [MarkedPoissonAnnulus.measure_windowObservation hB,Measure.restrict_apply hD]

theorem exists_nat_spectralWindow_bound {B : Set ℂ} (hBb : Bornology.IsBounded B) :
    ∃ k : ℕ,B⊆ball (0:ℂ) k := by
  obtain ⟨R,_,hR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  exact ⟨k,hR.trans (ball_subset_ball hk.le)⟩

def boundedWindowObservation (B : Set ℂ) (hBb : Bornology.IsBounded B) : State→BarycenterObservation :=
  windowObservationAt (exists_nat_spectralWindow_bound hBb).choose B

theorem measurable_boundedWindowObservation {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) : Measurable (boundedWindowObservation B hBb) :=
  measurable_windowObservationAt _ hB

theorem measure_boundedWindowObservation (x : State) {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    ((boundedWindowObservation B hBb x).finiteMeasure:Measure OrientedBarycenterPoint)=
      (atoms x).restrict ((fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B) :=
  measure_windowObservationAt x hB (exists_nat_spectralWindow_bound hBb).choose_spec

theorem integral_windowObservationAt_laplace {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {k : ℕ} (hSub : B⊆ball (0:ℂ) k)
    (f : Test OrientedBarycenterPoint) :
    (∫ x,(laplace (windowObservationAt k B x) f:ℝ) ∂law)=
      Real.exp (-physicalBarycenterPoissonExponent B (barycenterLaplaceSection f false)
        (barycenterLaplaceSection f true)) := by
  let s := Finset.range k
  let g (m : s) (p : MarkedPoissonAnnulus.State m.val) :=
    (laplace (MarkedPoissonAnnulus.windowObservation B p) f:ℝ)
  let G (x : (m : s)→MarkedPoissonAnnulus.State m.val) := ∏ m : s,g m (x m)
  have hg (m : s) : Measurable (g m) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable.comp
      (MarkedPoissonAnnulus.measurable_windowObservation m.val hB)
  have hG : Measurable G := Finset.univ.measurable_fun_prod fun m _ ↦ (hg m).comp (measurable_pi_apply m)
  have hE (x : State) : (laplace (windowObservationAt k B x) f:ℝ)=G (s.restrict x) :=
    laplace_finiteSum _ f
  simp_rw [hE]
  change (∫ x,G (s.restrict x) ∂Measure.infinitePi MarkedPoissonAnnulus.law)=_
  rw [integral_restrict_infinitePi MarkedPoissonAnnulus.law (s:=s) hG.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod (μ:=fun m : s ↦ MarkedPoissonAnnulus.law m.val) g]
  unfold g
  simp_rw [MarkedPoissonAnnulus.integral_windowObservation_laplace _ hB f,← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib,neg_inj]
  let K := physicalBarycenterPoissonKernel (barycenterLaplaceSection f false) (barycenterLaplaceSection f true)
  let J (w : ℂ) := ∫ t,K (w,t) ∂uniformBlockLocationLaw
  change (∑ m : s,∫ w in region m.val ∩ B,J w)=∫ w in B,J w
  have : IsFiniteMeasure ((volume:Measure ℂ).restrict B) :=
    isFiniteMeasure_restrict.mpr (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  have hJ : Integrable J ((volume:Measure ℂ).restrict B) := by
    have hM : Measurable J := (continuous_physicalBarycenterPoissonKernel _ _).stronglyMeasurable.integral_prod_right'.measurable
    apply Integrable.of_bound hM.aestronglyMeasurable 1
    apply ae_of_all
    intro w
    have hK t := physicalBarycenterPoissonKernel_mem_unitInterval
      (barycenterLaplaceSection_nonneg f false) (barycenterLaplaceSection_nonneg f true) (w,t)
    have hI : Integrable (fun t ↦ K (w,t)) uniformBlockLocationLaw := by
      have hC : Continuous (fun t ↦ K (w,t)) :=
        (continuous_physicalBarycenterPoissonKernel _ _).comp (continuous_const.prodMk continuous_id)
      apply Integrable.of_bound hC.aestronglyMeasurable 1
      exact ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hK t).1]; exact (hK t).2
    rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ (hK t).1)]
    exact (integral_mono hI (integrable_const _) (fun t ↦ (hK t).2)).trans_eq (by simp [measureReal_def])
  have hR (m : s) : (∫ w in region m.val∩B,J w)=(∫ w in region m.val,J w ∂(volume:Measure ℂ).restrict B) :=
    by rw [Measure.restrict_restrict (measurableSet_region m.val)]
  simp_rw [hR]
  rw [← integral_iUnion_fintype (fun m : s ↦ measurableSet_region m.val)
    (fun m n hmn ↦ pairwise_disjoint_region (fun h ↦ hmn (Subtype.ext h)))
    (fun _ ↦ hJ.integrableOn),iUnion_region_eq_ball,Measure.restrict_restrict measurableSet_ball,
    inter_eq_right.mpr hSub]

theorem boundedWindowObservationLaw_eq {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    observationLaw law (measurable_boundedWindowObservation hB hBb)=
      boundedWindowBarycenterPoissonObservationLaw B hBb := by
  let P := observationLaw law (measurable_boundedWindowObservation hB hBb)
  let Q := boundedWindowBarycenterPoissonObservationLaw B hBb
  have hTest (f : Test OrientedBarycenterPoint) :
      (∫ p,(laplace p f:ℝ) ∂P)=(∫ p,(laplace p f:ℝ) ∂Q) := by
    have hf : Continuous (fun p : BarycenterObservation ↦ (laplace p f:ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
    let ν := boundedWindowBarycenterPoissonSampleLaw B hBb
    change (∫ p,(laplace p f:ℝ) ∂law.map (boundedWindowObservation B hBb))=
      (∫ p,(laplace p f:ℝ) ∂(ν:Measure _).map barycenterPoissonObservation)
    rw [integral_map (measurable_boundedWindowObservation hB hBb).aemeasurable hf.aestronglyMeasurable,
      integral_map continuous_barycenterPoissonObservation.measurable.aemeasurable hf.aestronglyMeasurable]
    unfold boundedWindowObservation
    rw [integral_windowObservationAt_laplace hB hBb (exists_nat_spectralWindow_bound hBb).choose_spec f]
    simp_rw [laplace_barycenterPoissonObservation]
    exact (integral_boundedWindowBarycenterPoissonSampleLaw hBb _ _
      (barycenterLaplaceSection_nonneg f false) (barycenterLaplaceSection_nonneg f true)).symm
  have hLim : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 Q) := by
    apply tendsto_of_laplace (boundedWindowBarycenterPoissonObservationLaw_innerRegular B hBb)
    intro f
    rw [hTest]
    exact tendsto_const_nhds
  have : TopologicalSpace.PseudoMetrizableSpace BarycenterObservation := inferInstance
  exact tendsto_nhds_unique tendsto_const_nhds hLim

end NHBandPoisson.MarkedPoissonSample
