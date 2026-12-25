module

public import NHBandPoisson.LabeledPathPartitionSpectra
public import NHBandPoisson.PlanarLaplaceLawIdentity
public import NHBandPoisson.LengthControlledPartition

/-! The limiting partition processes are independent and their union
has the unit rate when their fractions sum to one. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported BigOperators

namespace NHBandPoisson

open PlanarVagueMeasure

variable {I : Type*} [Fintype I]

theorem isLocallyFiniteMeasure_sum_configurations (p : I → PlanarVagueMeasure) :
    IsLocallyFiniteMeasure (∑ i,(p i).measure) := by
  constructor
  intro z
  refine ⟨closedBall z 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ (isCompact_closedBall _ _).measure_lt_top

def PlanarVagueMeasure.superpose (p : I → PlanarVagueMeasure) : PlanarVagueMeasure :=
  ⟨∑ i,(p i).measure,isLocallyFiniteMeasure_sum_configurations p⟩

theorem PlanarVagueMeasure.testIntegral_superpose (p : I → PlanarVagueMeasure) (f : C_c(ℂ,ℝ)) :
    testIntegral f (superpose p)=∑ i,testIntegral f (p i) := by
  change (∫ w,f w ∂(∑ i,(p i).measure))=∑ i,∫ w,f w ∂(p i).measure
  exact integral_finsetSum_measure (fun _ _ ↦ f.integrable)

theorem PlanarVagueMeasure.continuous_superpose : Continuous (superpose (I:=I)) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  rw [show testIntegral f ∘ superpose (I:=I)=(fun p ↦ ∑ i,testIntegral f (p i)) from
    funext (fun p ↦ testIntegral_superpose p f)]
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_testIntegral f).comp (continuous_apply i))

theorem PlanarVagueMeasure.laplace_superpose (p : I → PlanarVagueMeasure) (f : PlanarLaplaceTest) :
    (laplace (superpose p) f:ℝ)=∏ i,(laplace (p i) f:ℝ) := by
  change Real.exp (-testIntegral f.val (superpose p))=∏ i,Real.exp (-testIntegral f.val (p i))
  rw [testIntegral_superpose,← Finset.sum_neg_distrib,Real.exp_sum]

theorem map_independentProportionalPlanarPoissonLaw_superpose
    (p : I → Ioi (0:ℝ)) (hP : (∑ i,(p i:ℝ))=1) :
    (independentProportionalPlanarPoissonLaw p).map superpose=unitPlanarPoissonLaw := by
  apply probabilityMeasure_eq_of_laplace_of_innerRegular
    (innerRegular_probabilityMeasure_map_continuous _ continuous_superpose
      (independentProportionalPlanarPoissonLaw_innerRegular p)) unitPlanarPoissonLaw_innerRegular
  intro f
  have hF : Measurable (fun q ↦ (laplace q f:ℝ)) := (bandPointProcessLaplaceContinuous f).measurable
  change (∫ q,(laplace q f:ℝ) ∂((independentProportionalPlanarPoissonLaw p :
    Measure (I→PlanarVagueMeasure)).map superpose))=_
  rw [integral_map continuous_superpose.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [laplace_superpose]
  change (∫ q : I → PlanarVagueMeasure,(∏ i,(laplace (q i) f:ℝ)) ∂
    independentPlanarLaws (fun i ↦ proportionalPlanarPoissonLaw (p i)))=_
  rw [integral_independentPlanarLaws_jointLaplace _ (fun _ ↦ f)]
  simp_rw [integral_proportionalPlanarPoissonLaw_laplace]
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.sum_mul,hP,one_mul,
    integral_unitPlanarPoissonLaw_laplace,unitPlanarPoissonLaplace]

theorem OpenPathPartition.sum_labeledLeafProportions
    (L : ℕ → ℕ) (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf) (hL : ∀ n,0<L n)
    (p : I → Ioi (0:ℝ))
    (hP : ∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) :
    (∑ i,(p i:ℝ))=1 := by
  have h := tendsto_finsetSum Finset.univ (fun i _ ↦ hP i)
  have hEq (n : ℕ) : (∑ i,((P n).leafLength (e n i):ℝ)/(L n:ℝ))=1 := by
    rw [← Finset.sum_div,← Nat.cast_sum,(e n).sum_comp (P n).leafLength,(P n).sum_leafLength]
    exact div_self (by exact_mod_cast (hL n).ne')
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall hEq))
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1))

end NHBandPoisson
