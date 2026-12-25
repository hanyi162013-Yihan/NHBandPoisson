module

public import NHBandPoisson.MarkedPoissonAnnulus
public import NHBandPoisson.WeakObservationLawStability

/-! The full-plane Poisson process with uniform locations and two
orientation tags, constructed from independent annular samples. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson

open LocallyFiniteBorelObservation

theorem exists_nat_spectral_bound_on_tsupport (f : C_c(OrientedBarycenterPoint, ℝ)) :
    ∃ k : ℕ, ∀ b w t, (k:ℝ)≤‖w‖ → f (b,(w,t))=0 := by
  let projection (p : OrientedBarycenterPoint) := p.2.1
  have hc : Continuous projection := continuous_fst.comp continuous_snd
  obtain ⟨R,_,hSupport⟩ :=
    (f.hasCompactSupport.image hc).isBounded.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  refine ⟨k,fun b w t hw ↦ ?_⟩
  by_contra! h
  have hMem : w∈ball (0:ℂ) R :=
    hSupport ⟨(b,(w,t)),subset_tsupport _ (mem_support.mpr h),rfl⟩
  rw [mem_ball,dist_zero_right] at hMem
  exact (not_lt_of_ge (hk.le.trans hw)) hMem

theorem markedSpatialLaplaceIntensity_eq_zero (f : CompactLaplaceTest OrientedBarycenterPoint)
    {w : ℂ} (h : ∀ b t,f.val (b,(w,t))=0) : markedSpatialLaplaceIntensity f w=0 := by
  unfold markedSpatialLaplaceIntensity markedSpatialLaplaceKernel
  simp_rw [h,add_zero,neg_zero,Real.exp_zero,sub_self,integral_zero]

theorem integrable_markedSpatialLaplaceIntensity (f : CompactLaplaceTest OrientedBarycenterPoint) :
    Integrable (markedSpatialLaplaceIntensity f) volume := by
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f.val
  let B := ball (0:ℂ) k
  have hI : Integrable (B.indicator (fun _ ↦ (1:ℝ))) volume :=
    integrable_indicator_iff measurableSet_ball |>.mpr
      (integrableOn_const (C := (1:ℝ)) (measure_ball_lt_top (μ:=volume)).ne)
  apply hI.mono' (measurable_markedSpatialLaplaceIntensity f).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  by_cases hw : w∈B
  · rw [indicator_of_mem hw,Real.norm_of_nonneg (markedSpatialLaplaceIntensity_mem_unitInterval f w).1]
    exact (markedSpatialLaplaceIntensity_mem_unitInterval f w).2
  · have hw' : (k:ℝ)≤‖w‖ := by simpa [B,mem_ball,dist_zero_right,not_lt] using hw
    rw [indicator_of_notMem hw,markedSpatialLaplaceIntensity_eq_zero f (fun b t ↦ hk b w t hw'),norm_zero]

namespace MarkedPoissonSample

open PlanarPoissonWindow

abbrev State := (m : ℕ) → MarkedPoissonAnnulus.State m

def law : Measure State := Measure.infinitePi MarkedPoissonAnnulus.law

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi MarkedPoissonAnnulus.law))

def atoms (x : State) : Measure OrientedBarycenterPoint :=
  Measure.sum (fun m ↦ (MarkedPoissonAnnulus.configuration m (x m)).measure)

def spectralBall (k : ℕ) : Set OrientedBarycenterPoint :=
  (fun p ↦ p.2.1) ⁻¹' ball (0:ℂ) k

theorem isOpen_spectralBall (k : ℕ) : IsOpen (spectralBall k) :=
  isOpen_ball.preimage (continuous_fst.comp continuous_snd)

theorem atoms_spectralBall_eq_finsetSum (x : State) (k : ℕ) :
    atoms x (spectralBall k)=
      ∑ m∈Finset.range k,(MarkedPoissonAnnulus.configuration m (x m)).measure (spectralBall k) := by
  classical
  have hB := (isOpen_spectralBall k).measurableSet
  rw [atoms,Measure.sum_apply _ hB]
  apply tsum_eq_sum
  intro m hm
  have hkm : k≤m := by simpa using hm
  change ((MarkedPoissonAnnulus.atoms m (x m)).finiteMeasure:Measure OrientedBarycenterPoint)
    (spectralBall k)=0
  unfold MarkedPoissonAnnulus.atoms
  rw [FiniteBorelObservation.ofAtoms_measure_eq_atomCount _ _ hB]
  have hEmpty : (Finset.univ.filter (fun i : Bool×Fin (x m).1 ↦
      (i.1,(((x m).2 i.2.val).1.val,((x m).2 i.2.val).2))∈spectralBall k))=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact Set.disjoint_left.mp (disjoint_ball_support k m hkm) hi ((x m).2 i.2.val).1.property
  simp [FiniteBorelObservation.atomCount,hEmpty]

instance (x : State) : IsLocallyFiniteMeasure (atoms x) := by
  constructor
  intro p
  obtain ⟨k,hk⟩ := exists_nat_gt ‖p.2.1‖
  have hp : p∈spectralBall k := by simpa [spectralBall,mem_ball,dist_zero_right] using hk
  refine ⟨spectralBall k,(isOpen_spectralBall k).mem_nhds hp,?_⟩
  rw [atoms_spectralBall_eq_finsetSum]
  apply (ENNReal.sum_ne_top.mpr (fun m _ ↦ ?_)).lt_top
  exact measure_ne_top ((MarkedPoissonAnnulus.atoms m (x m)).finiteMeasure:Measure OrientedBarycenterPoint) _

def configuration (x : State) : MarkedVagueSpectrum := ⟨atoms x,inferInstance⟩

theorem testIntegral_configuration (x : State) (f : C_c(OrientedBarycenterPoint, ℝ)) {k : ℕ}
    (hf : ∀ b w t, (k:ℝ)≤‖w‖ → f (b,(w,t))=0) :
    testIntegral f (configuration x)=
      ∑ m∈Finset.range k,testIntegral f (MarkedPoissonAnnulus.configuration m (x m)) := by
  change (∫ p,f p ∂atoms x)=_
  have hi : Integrable f (atoms x) := f.integrable
  unfold atoms at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_eq_sum
  intro m hm
  have hkm : k≤m := by simpa using hm
  have hkm' : (k:ℝ)≤m := by exact_mod_cast hkm
  change testIntegral f (MarkedPoissonAnnulus.configuration m (x m))=0
  rw [MarkedPoissonAnnulus.testIntegral_configuration]
  apply Finset.sum_eq_zero
  intro j _
  have hj := hkm'.trans ((x m).2 j).1.property.1
  simp [MarkedPoissonAnnulus.pairTest,hf _ _ _ hj]

theorem continuous_configuration : Continuous configuration := by
  apply continuous_iff_testIntegral.mpr
  intro f
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f
  change Continuous (fun x ↦ testIntegral f (configuration x))
  simp_rw [fun x ↦ testIntegral_configuration x f hk]
  exact continuous_finsetSum _ (fun m _ ↦
    ((continuous_testIntegral f).comp (MarkedPoissonAnnulus.continuous_configuration m)).comp
      (continuous_apply m))

theorem integral_configuration_laplace (f : CompactLaplaceTest OrientedBarycenterPoint) :
    (∫ x,(laplace (configuration x) f:ℝ) ∂law)=
      Real.exp (-(∫ w,markedSpatialLaplaceIntensity f w)) := by
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f.val
  let s := Finset.range k
  let G (x : (m : s) → MarkedPoissonAnnulus.State m.val) :=
    ∏ m : s,(laplace (MarkedPoissonAnnulus.configuration m.val (x m)) f:ℝ)
  have hLap : Continuous (fun p : MarkedVagueSpectrum ↦ (laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  have hG : Continuous G := continuous_finsetProd _ fun m _ ↦
    (hLap.comp (MarkedPoissonAnnulus.continuous_configuration m.val)).comp (continuous_apply m)
  have hPoint (x : State) : (laplace (configuration x) f:ℝ)=G (s.restrict x) := by
    change Real.exp (-testIntegral f.val (configuration x))=_
    rw [testIntegral_configuration x f.val hk,← Finset.sum_neg_distrib,Real.exp_sum]
    exact (Finset.prod_coe_sort s (fun m ↦
      Real.exp (-testIntegral f.val (MarkedPoissonAnnulus.configuration m (x m))))).symm
  simp_rw [hPoint]
  change (∫ x,G (s.restrict x) ∂Measure.infinitePi MarkedPoissonAnnulus.law)=_
  rw [integral_restrict_infinitePi MarkedPoissonAnnulus.law (s:=s) hG.measurable.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod (μ:=fun m : s ↦ MarkedPoissonAnnulus.law m.val)
    (fun m p ↦ (laplace (MarkedPoissonAnnulus.configuration m.val p) f:ℝ))]
  simp_rw [MarkedPoissonAnnulus.integral_configuration_laplace,← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib,neg_inj]
  rw [← integral_iUnion_fintype (fun m : s ↦ measurableSet_region m.val)
    (fun m n hmn ↦ pairwise_disjoint_region (fun h ↦ hmn (Subtype.ext h)))
    (fun _ ↦ (integrable_markedSpatialLaplaceIntensity f).integrableOn),iUnion_region_eq_ball]
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  exact Eventually.of_forall fun w ↦ by
    by_cases hw : w∈ball (0:ℂ) k
    · rw [indicator_of_mem hw]
    · have hw' : (k:ℝ)≤‖w‖ := by simpa [mem_ball,dist_zero_right,not_lt] using hw
      rw [indicator_of_notMem hw,markedSpatialLaplaceIntensity_eq_zero f (fun b t ↦ hk b w t hw')]

end MarkedPoissonSample

def wholeMarkedPoissonLaw : ProbabilityMeasure MarkedVagueSpectrum :=
  observationLaw MarkedPoissonSample.law MarkedPoissonSample.continuous_configuration.measurable

theorem wholeMarkedPoissonLaw_innerRegular :
    (wholeMarkedPoissonLaw:Measure MarkedVagueSpectrum).InnerRegularWRT IsCompact IsOpen := by
  let P : ProbabilityMeasure MarkedPoissonSample.State := ⟨MarkedPoissonSample.law,inferInstance⟩
  exact innerRegular_probabilityMeasure_map_continuous P MarkedPoissonSample.continuous_configuration
    (innerRegularWRT_isCompact_isOpen _)

theorem integral_wholeMarkedPoissonLaw_laplace (f : CompactLaplaceTest OrientedBarycenterPoint) :
    (∫ p,(laplace p f:ℝ) ∂wholeMarkedPoissonLaw)=
      Real.exp (-(∫ w,markedSpatialLaplaceIntensity f w)) := by
  change (∫ p,(laplace p f:ℝ) ∂MarkedPoissonSample.law.map MarkedPoissonSample.configuration)=_
  have h : Continuous (fun p : MarkedVagueSpectrum ↦ (laplace p f:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  rw [integral_map MarkedPoissonSample.continuous_configuration.measurable.aemeasurable
    h.aestronglyMeasurable]
  exact MarkedPoissonSample.integral_configuration_laplace f

end NHBandPoisson
