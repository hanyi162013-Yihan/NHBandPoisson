module

public import NHBandPoisson.MarkedPoissonWholePlane
public import NHBandPoisson.PhysicalMaximizerWeakLaw

/-! Bounded-window convergence of the oriented location observations
implies vague convergence on the full unfolded spectral plane. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal CompactlySupported Classical

namespace NHBandPoisson

open LocallyFiniteBorelObservation

theorem continuous_finiteOrientedObservation :
    Continuous (finite : BarycenterObservation→MarkedVagueSpectrum) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f.toBoundedContinuousFunction).comp
    FiniteBorelObservation.isEmbedding_finiteMeasure.continuous

def wholeOrientedObservation {I : Type*} [Fintype I] (x : I→OrientedBarycenterPoint) : MarkedVagueSpectrum :=
  finite (FiniteBorelObservation.ofAtoms Finset.univ x)

theorem continuous_wholeOrientedObservation {I : Type*} [Fintype I] :
    Continuous (wholeOrientedObservation (I:=I)) := continuous_finite_ofAtoms _

def windowOrientedObservation {Ω I : Type*} [Fintype I] (B : Set ℂ)
    (x : Ω→I→OrientedBarycenterPoint) : Ω→BarycenterObservation :=
  FiniteBorelObservation.ofFilteredAtoms (fun ω i ↦ (x ω i).2.1∈B) x

theorem measurable_windowOrientedObservation {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {B : Set ℂ} (hB : MeasurableSet B) {x : Ω→I→OrientedBarycenterPoint} (hx : Measurable x) :
    Measurable (windowOrientedObservation B x) := by
  apply FiniteBorelObservation.measurable_ofFilteredAtoms _ hx
  intro i
  exact ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hx)) hB

theorem testIntegral_wholeOrientedObservation_eq_window
    {Ω I : Type*} [Fintype I] {B : Set ℂ} {x : Ω→I→OrientedBarycenterPoint} (ω : Ω)
    (f : C_c(OrientedBarycenterPoint, ℝ)) (h : ∀ p : OrientedBarycenterPoint,p.2.1∉B → f p=0) :
    testIntegral f (wholeOrientedObservation (x ω))=
      testIntegral f (finite (windowOrientedObservation B x ω)) := by
  unfold wholeOrientedObservation windowOrientedObservation FiniteBorelObservation.ofFilteredAtoms
  rw [testIntegral_finite_ofAtoms,testIntegral_finite_ofAtoms,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (x ω i).2.1∈B
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi,h (x ω i) hi]

theorem integral_boundedWindow_vagueLaplace {B : Set ℂ} (hBb : Bornology.IsBounded B)
    (f : CompactLaplaceTest OrientedBarycenterPoint) :
    (∫ p,(laplace (finite p) f:ℝ) ∂boundedWindowBarycenterPoissonObservationLaw B hBb)=
      Real.exp (-(∫ w in B,markedSpatialLaplaceIntensity f w)) := by
  let sectionTest (b : Bool) : C(ℂ×ℝ,ℝ) :=
    ⟨fun p ↦ f.val (b,p),f.val.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h0 (b : Bool) : 0≤sectionTest b := fun p ↦ f.property (b,p)
  let Q := boundedWindowBarycenterPoissonSampleLaw B hBb
  have hF : Continuous (fun p : BarycenterObservation ↦ (laplace (finite p) f:ℝ)) :=
    continuous_subtype_val.comp (((continuous_apply f).comp continuous_laplace).comp
      continuous_finiteOrientedObservation)
  change (∫ p,(laplace (finite p) f:ℝ) ∂(Q:Measure _).map barycenterPoissonObservation)=_
  have hQ := integral_boundedWindowBarycenterPoissonSampleLaw hBb
    (sectionTest false) (sectionTest true) (h0 false) (h0 true)
  change (∫ p,poissonIIDLaplace (fun q ↦ sectionTest false q+sectionTest true q) p ∂Q)=
    Real.exp (-(∫ w in B,markedSpatialLaplaceIntensity f w)) at hQ
  rw [integral_map (μ:=(Q:Measure _)) continuous_barycenterPoissonObservation.measurable.aemeasurable
    hF.aestronglyMeasurable,← hQ]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ by
    change Real.exp (-testIntegral f.val (finite (barycenterPoissonObservation p)))=_
    unfold barycenterPoissonObservation poissonIIDLaplace
    rw [testIntegral_finite_ofAtoms,Fintype.sum_prod_type,Fintype.sum_bool]
    change Real.exp (-((∑ j : Fin p.1,f.val (true,p.2 j.val))+
      ∑ j : Fin p.1,f.val (false,p.2 j.val)))=_
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f.val (true,p.2 j)),
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f.val (false,p.2 j)),Finset.sum_add_distrib]
    congr 2
    exact add_comm _ _

/-- Consistent convergence in each fixed spectral disk gives the
full-plane law by testing only within disks that contain the support. -/
theorem tendsto_wholeMarkedObservationLaw_of_windows
    {Ω I : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,Fintype (I n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (x : ∀ n,Ω n→I n→OrientedBarycenterPoint) (hx : ∀ n,Measurable (x n))
    (hWindows : ∀ k : ℕ,
      Tendsto (fun n ↦ observationLaw (μ n) (measurable_windowOrientedObservation
        (measurableSet_ball (x:=0) (ε:=(k:ℝ))) (hx n))) atTop
        (𝓝 (boundedWindowBarycenterPoissonObservationLaw (ball (0:ℂ) k) isBounded_ball))) :
    Tendsto (fun n ↦ observationLaw (μ n) (continuous_wholeOrientedObservation.measurable.comp (hx n)))
      atTop (𝓝 wholeMarkedPoissonLaw) := by
  apply tendsto_of_laplace wholeMarkedPoissonLaw_innerRegular
  intro f
  obtain ⟨k,hk⟩ := exists_nat_spectral_bound_on_tsupport f.val
  let B := ball (0:ℂ) k
  let T : C(BarycenterObservation,Icc (0:ℝ) 1) :=
    ⟨fun p ↦ laplace (finite p) f,((continuous_apply f).comp continuous_laplace).comp
      continuous_finiteOrientedObservation⟩
  let F : BoundedContinuousFunction BarycenterObservation ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨Subtype.val,continuous_subtype_val⟩).compContinuous T
  have hF (p : BarycenterObservation) : F p=(laplace (finite p) f:ℝ) := rfl
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hWindows k) F
  simp_rw [hF,integral_boundedWindow_vagueLaplace isBounded_ball f] at hT
  have hOut {w : ℂ} (hw : w∉B) : (k:ℝ)≤‖w‖ := by
    simpa [B,mem_ball,dist_zero_right,not_lt] using hw
  have hInt : (∫ w in B,markedSpatialLaplaceIntensity f w)=∫ w,markedSpatialLaplaceIntensity f w := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact ae_of_all _ fun w ↦ by
      by_cases hw : w∈B
      · exact indicator_of_mem hw _
      · rw [indicator_of_notMem hw,markedSpatialLaplaceIntensity_eq_zero f (fun b t ↦ hk b w t (hOut hw))]
  rw [integral_wholeMarkedPoissonLaw_laplace,← hInt]
  apply hT.congr
  intro n
  have hMeas : Measurable (fun p : MarkedVagueSpectrum ↦ (laplace p f:ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable
  have hW := measurable_windowOrientedObservation (B:=B) measurableSet_ball (hx n)
  have hWhole := continuous_wholeOrientedObservation.measurable.comp (hx n)
  change (∫ p,(laplace (finite p) f:ℝ) ∂(μ n).map (windowOrientedObservation B (x n)))=
    ∫ p,(laplace p f:ℝ) ∂(μ n).map (wholeOrientedObservation ∘ x n)
  have hFW : Measurable (fun p : BarycenterObservation ↦ (laplace (finite p) f:ℝ)) :=
    hMeas.comp continuous_finiteOrientedObservation.measurable
  rw [integral_map (μ:=μ n) hW.aemeasurable hFW.aestronglyMeasurable,
    integral_map (μ:=μ n) hWhole.aemeasurable hMeas.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    change Real.exp (-testIntegral f.val (finite (windowOrientedObservation B (x n) ω)))=
      Real.exp (-testIntegral f.val (wholeOrientedObservation (x n ω)))
    rw [testIntegral_wholeOrientedObservation_eq_window ω f.val (fun p hp ↦ hk p.1 p.2.1 p.2.2 (hOut hp))]

variable {W L : ℕ}

def wholePeriodicBarycenterObservation (s : ℝ) (z : ℂ) (A : BandMatrix W L) : MarkedVagueSpectrum :=
  wholeOrientedObservation (periodicBarycenterAtoms s z A)

theorem measurable_wholePeriodicBarycenterObservation (s : ℝ) (z : ℂ) :
    Measurable (wholePeriodicBarycenterObservation (W:=W) (L:=L) s z) :=
  continuous_wholeOrientedObservation.measurable.comp (measurable_periodicBarycenterAtoms s z)

def wholePeriodicMaximizerObservation (s : ℝ) (z : ℂ) (A : BandMatrix W L) : MarkedVagueSpectrum :=
  wholeOrientedObservation (periodicMaximizerAtoms s z A)

theorem measurable_wholePeriodicMaximizerObservation (s : ℝ) (z : ℂ) :
    Measurable (wholePeriodicMaximizerObservation (W:=W) (L:=L) s z) :=
  continuous_wholeOrientedObservation.measurable.comp (measurable_periodicMaximizerAtoms s z)

theorem periodicMaximizerAtoms_spectrum_eq_barycenter (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (i : Bool×Fin (Fintype.card (Site W L))) :
    (periodicMaximizerAtoms s z A i).2.1=(periodicBarycenterAtoms s z A i).2.1 := by
  rcases i with ⟨b,j⟩
  cases b <;> rfl

def BulkPeriodicWholeLocationLawLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_wholePeriodicBarycenterObservation (s n) (z n))) atTop (𝓝 wholeMarkedPoissonLaw) ∧
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        (measurable_wholePeriodicMaximizerObservation (s n) (z n))) atTop (𝓝 wholeMarkedPoissonLaw)

theorem bulkPeriodicWholeLocationLawLimit_of_windowLaws
    (hBary : BulkPeriodicBarycenterWeakLawLimit) (hMax : BulkPeriodicMaximizerWeakLawLimit) :
    BulkPeriodicWholeLocationLawLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz s
  let μ n := matrixLaw (W n) (L n)
  refine ⟨?_,?_⟩
  · exact tendsto_wholeMarkedObservationLaw_of_windows μ
      (fun n ↦ periodicBarycenterAtoms (s n) (z n)) (fun n ↦ measurable_periodicBarycenterAtoms (s n) (z n))
      (fun k ↦ hBary δ hδ hδ' W L hW hL hN hScale z hz (ball 0 k) measurableSet_ball isBounded_ball)
  · apply tendsto_wholeMarkedObservationLaw_of_windows μ
      (fun n ↦ periodicMaximizerAtoms (s n) (z n)) (fun n ↦ measurable_periodicMaximizerAtoms (s n) (z n))
    intro k
    have hEq (n : ℕ) : windowOrientedObservation (ball (0:ℂ) k)
        (periodicMaximizerAtoms (W:=W n) (L:=L n) (s n) (z n))=
        periodicMaximizerObservation (s n) (z n) (ball 0 k) := by
      unfold windowOrientedObservation periodicMaximizerObservation
      simp_rw [periodicMaximizerAtoms_spectrum_eq_barycenter]
    convert hMax δ hδ hδ' W L hW hL hN hScale z hz (ball 0 k) measurableSet_ball isBounded_ball using 1
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ n).map (windowOrientedObservation (ball (0:ℂ) k)
      (periodicMaximizerAtoms (s n) (z n)))=(μ n).map (periodicMaximizerObservation (s n) (z n) (ball 0 k))
    rw [hEq n]

end NHBandPoisson
