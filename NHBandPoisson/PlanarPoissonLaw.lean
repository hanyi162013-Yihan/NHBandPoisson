module

public import NHBandPoisson.PlanarPoissonWindows
public import NHBandPoisson.PoissonStatement
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Construct the unit-intensity planar Poisson process from independent
Poisson samples on disjoint annuli, and compute its Laplace functional. -/

@[expose] public section

open MeasureTheory Filter Metric Set Function
open scoped ENNReal NNReal CompactlySupported Topology

namespace NHBandPoisson

noncomputable section

namespace PlanarPoissonWindow

theorem pairwise_disjoint_region : Pairwise (Disjoint on region) := by
  intro m n h
  apply disjoint_left.mpr
  intro z hz hw
  change (m:ℝ)≤‖z‖ ∧ ‖z‖<(m:ℝ)+1 at hz
  change (n:ℝ)≤‖z‖ ∧ ‖z‖<(n:ℝ)+1 at hw
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · have hm : (m:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_iff.mpr h₁)
    exact (not_lt_of_ge (hm.trans hw.1)) hz.2
  · have hn : (n:ℝ)+1≤m := by exact_mod_cast (Nat.succ_le_iff.mpr h₂)
    exact (not_lt_of_ge (hn.trans hz.1)) hw.2

theorem iUnion_region_eq_ball (k : ℕ) :
    (⋃ m : Finset.range k,region m.val)=ball (0:ℂ) k := by
  ext z
  rw [Set.mem_iUnion,mem_ball,dist_zero_right]
  constructor
  · rintro ⟨m,hm⟩
    have hmk : (m.val:ℝ)+1≤k := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp m.property))
    exact hm.2.trans_le hmk
  · intro hz
    let m := ⌊‖z‖⌋₊
    have hm₁ : (m:ℝ)≤‖z‖ := Nat.floor_le (norm_nonneg _)
    have hm₂ : ‖z‖<(m:ℝ)+1 := Nat.lt_floor_add_one _
    have hm : m<k := by exact_mod_cast hm₁.trans_lt hz
    exact ⟨⟨m,Finset.mem_range.mpr hm⟩,⟨hm₁,hm₂⟩⟩

theorem disjoint_ball_support (k m : ℕ) (h : k≤m) :
    Disjoint (ball (0:ℂ) k) (support m) := by
  apply disjoint_left.mpr
  intro z hz hw
  rw [mem_ball,dist_zero_right] at hz
  have h' : (k:ℝ)≤m := by exact_mod_cast h
  exact (not_lt_of_ge (h'.trans hw.1)) hz

end PlanarPoissonWindow

namespace PlanarPoissonSample

open PlanarPoissonWindow

abbrev State := (m : ℕ) → PlanarPoissonWindow.State m

def law : Measure State := Measure.infinitePi PlanarPoissonWindow.law

instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi PlanarPoissonWindow.law))

def atoms (x : State) : Measure ℂ := Measure.sum (fun m ↦ PlanarPoissonWindow.atoms (x m))

theorem atoms_ball_eq_finsetSum (x : State) (k : ℕ) :
    atoms x (ball (0:ℂ) k)=
      ∑ m ∈ Finset.range k,PlanarPoissonWindow.atoms (x m) (ball (0:ℂ) k) := by
  rw [atoms,Measure.sum_apply _ measurableSet_ball]
  apply tsum_eq_sum
  intro m hm
  exact atoms_apply_eq_zero_of_disjoint (x m) measurableSet_ball
    (disjoint_ball_support k m (by simpa using hm))

instance (x : State) : IsLocallyFiniteMeasure (atoms x) := by
  constructor
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt ‖z‖
  have hz : z∈ball (0:ℂ) k := by rwa [mem_ball,dist_zero_right]
  refine ⟨ball (0:ℂ) k,isOpen_ball.mem_nhds hz,?_⟩
  rw [atoms_ball_eq_finsetSum]
  exact (ENNReal.sum_ne_top.mpr (fun m _ ↦ measure_ne_top _ _)).lt_top

def configuration (x : State) : PlanarVagueMeasure := ⟨atoms x,inferInstance⟩

private theorem exists_nat_bound_on_tsupport (f : C_c(ℂ, ℝ)) :
    ∃ k : ℕ, ∀ z, (k:ℝ)≤‖z‖ → f z=0 := by
  obtain ⟨R,hR,hSupport⟩ := f.hasCompactSupport.isBounded.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  refine ⟨k,fun z hz ↦ ?_⟩
  by_contra! h
  have hMem := hSupport (subset_tsupport _ (mem_support.mpr h))
  rw [mem_ball,dist_zero_right] at hMem
  exact (not_lt_of_ge (hk.le.trans hz)) hMem

theorem testIntegral_configuration (x : State) (f : C_c(ℂ, ℝ)) {k : ℕ}
    (hf : ∀ z, (k:ℝ)≤‖z‖ → f z=0) :
    PlanarVagueMeasure.testIntegral f (configuration x)=
      ∑ m ∈ Finset.range k,sumTest f (x m) := by
  change (∫ z,f z ∂atoms x)=_
  have hi : Integrable f (atoms x) := f.integrable
  unfold atoms at hi ⊢
  rw [integral_sum_measure hi]
  simp_rw [integral_atoms]
  apply tsum_eq_sum
  intro m hm
  have hkm : k≤m := by simpa using hm
  have hkm' : (k:ℝ)≤m := by exact_mod_cast hkm
  unfold sumTest
  exact Finset.sum_eq_zero (fun j _ ↦ hf _ (hkm'.trans ((x m).2 j).property.1))

theorem continuous_configuration : Continuous configuration := by
  apply PlanarVagueMeasure.continuous_iff_testIntegral.mpr
  intro f
  obtain ⟨k,hk⟩ := exists_nat_bound_on_tsupport f
  change Continuous (fun ω ↦ PlanarVagueMeasure.testIntegral f (configuration ω))
  simp_rw [fun x ↦ testIntegral_configuration x f hk]
  exact continuous_finsetSum (Finset.range k) (fun m _ ↦
    (continuous_sumTest f).comp (continuous_apply m))

/-- The Laplace transform of the full Poisson counting measure. -/
theorem integral_configuration_laplace (f : PlanarLaplaceTest) :
    (∫ x, (PlanarVagueMeasure.laplace (configuration x) f : ℝ) ∂law)=
      unitPlanarPoissonLaplace f.val := by
  obtain ⟨k,hk⟩ := exists_nat_bound_on_tsupport f.val
  let s := Finset.range k
  let G (x : (m : s) → PlanarPoissonWindow.State m.val) :=
    ∏ m : s,Real.exp (-(sumTest f.val (x m)))
  have hG : Continuous G := continuous_finsetProd _ fun m _ ↦
    (Real.continuous_exp.comp (continuous_sumTest f.val).neg).comp (continuous_apply m)
  have hPoint (x : State) : (PlanarVagueMeasure.laplace (configuration x) f : ℝ)=G (s.restrict x) := by
    change Real.exp (-PlanarVagueMeasure.testIntegral f.val (configuration x))=_
    rw [testIntegral_configuration x f.val hk,← Finset.sum_neg_distrib,Real.exp_sum]
    exact (Finset.prod_coe_sort s (fun m ↦ Real.exp (-(sumTest f.val (x m))))).symm
  simp_rw [hPoint]
  change (∫ x,G (s.restrict x) ∂Measure.infinitePi PlanarPoissonWindow.law)=_
  rw [integral_restrict_infinitePi PlanarPoissonWindow.law (s:=s) hG.measurable.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod (μ:=fun m : s ↦ PlanarPoissonWindow.law m.val)
    (fun m p ↦ Real.exp (-(sumTest f.val p)))]
  simp_rw [integral_exp_neg_sumTest,← Real.exp_sum]
  unfold unitPlanarPoissonLaplace
  congr 1
  let g (z : ℂ) := 1-Real.exp (-f.val z)
  have hg : Continuous g := continuous_const.sub (Real.continuous_exp.comp f.val.continuous.neg)
  have hgSupport : HasCompactSupport g := f.val.hasCompactSupport.of_isClosed_subset isClosed_closure
    (closure_mono (fun z hz ↦ mem_support.mpr (fun h ↦ mem_support.mp hz (by simp [g,h]))))
  have hgI : Integrable g volume := hg.integrable_of_hasCompactSupport hgSupport
  have hBall : (∫ z in ball (0:ℂ) k,g z)=∫ z,g z := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      by_cases hz : z∈ball (0:ℂ) k
      · rw [Set.indicator_of_mem hz]
      · have hz' : (k:ℝ)≤‖z‖ := by simpa [mem_ball,dist_zero_right,not_lt] using hz
        rw [Set.indicator_of_notMem hz]
        simp [g,hk z hz']
  rw [Finset.sum_neg_distrib,neg_inj]
  change (∑ m : s,∫ z in region m.val,g z)=∫ z,g z
  rw [← integral_iUnion_fintype (fun m : s ↦ measurableSet_region m.val)
      (fun m n hmn ↦ pairwise_disjoint_region (fun h ↦ hmn (Subtype.ext h)))
      (fun m ↦ hgI.integrableOn),iUnion_region_eq_ball]
  exact hBall

end PlanarPoissonSample

/-- The law of the unit-intensity planar Poisson counting measure. -/
def unitPlanarPoissonLaw : ProbabilityMeasure PlanarVagueMeasure :=
  ⟨PlanarPoissonSample.law.map PlanarPoissonSample.configuration,inferInstance⟩

theorem integral_unitPlanarPoissonLaw_laplace (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂unitPlanarPoissonLaw)=unitPlanarPoissonLaplace f.val := by
  change (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂
    PlanarPoissonSample.law.map PlanarPoissonSample.configuration)=_
  have h : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  rw [integral_map PlanarPoissonSample.continuous_configuration.measurable.aemeasurable
    h.aestronglyMeasurable]
  exact PlanarPoissonSample.integral_configuration_laplace f

theorem unitPlanarPoissonLaw_innerRegular :
    (unitPlanarPoissonLaw : Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen := by
  intro U hU r hr
  let X := PlanarPoissonSample.configuration
  have hX : Continuous X := PlanarPoissonSample.continuous_configuration
  change r<(PlanarPoissonSample.law.map X) U at hr
  rw [Measure.map_apply hX.measurable hU.measurableSet] at hr
  obtain ⟨K,hKU,hK,hrK⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite PlanarPoissonSample.law
      (hU.preimage hX).measurableSet r hr
  have hCX : IsCompact (X '' K) := hK.1.image hX
  refine ⟨X '' K,Set.image_subset_iff.mpr hKU,hCX,?_⟩
  have hT₂ : T2Space PlanarVagueMeasure :=
    (show Topology.IsEmbedding PlanarVagueMeasure.laplace from
      ⟨PlanarVagueMeasure.isInducing_laplace,PlanarVagueMeasure.injective_laplace⟩).t2Space
  change _<(PlanarPoissonSample.law.map X) (X '' K)
  rw [Measure.map_apply hX.measurable hCX.isClosed.measurableSet]
  exact hrK.trans_le (measure_mono (Set.subset_preimage_image _ _))

end

end NHBandPoisson
