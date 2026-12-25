module

public import NHBandPoisson.CompactWindowProbe
public import NHBandPoisson.PoissonWindowCountLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Extend the limiting Poisson Laplace formula from continuous
tests to nonnegative step tests on compact windows. -/

@[expose] public section

open Filter MeasureTheory Function Metric Set
open scoped ENNReal NNReal Topology CompactlySupported BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

/-- The step function assigning an independent coefficient to each window. -/
noncomputable def planarWindowStep (B : I→Set ℂ) (t : I→ℝ) (w : ℂ) : ℝ :=
  ∑ i,t i*(B i).indicator 1 w

theorem integral_planarWindowStep_of_finiteMeasure (μ : Measure ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hF : ∀ i,μ (B i)≠∞) (t : I→ℝ) :
    (∫ w,planarWindowStep B t w ∂μ)=∑ i,t i*μ.real (B i) := by
  have hI (i : I) : Integrable ((B i).indicator (1 : ℂ→ℝ)) μ :=
    (integrable_indicator_iff (hB i)).mpr (integrableOn_const (hF i))
  unfold planarWindowStep
  rw [integral_finsetSum _ (fun i _ ↦ (hI i).const_mul (t i))]
  simp_rw [integral_const_mul,integral_indicator_one (hB _)]

theorem integral_planarWindowStep (μ : Measure ℂ) [IsLocallyFiniteMeasure μ]
    {B : I→Set ℂ} (hB : ∀ i,IsCompact (B i)) (t : I→ℝ) :
    (∫ w,planarWindowStep B t w ∂μ)=∑ i,t i*μ.real (B i) :=
  integral_planarWindowStep_of_finiteMeasure μ (fun i ↦ (hB i).measurableSet)
    (fun i ↦ (hB i).measure_lt_top.ne) t

set_option maxHeartbeats 1500000 in
theorem integral_unitPlanarPoissonLaw_windowLaplace {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (t : I→ℝ) (ht : ∀ i,0≤t i) :
    (∫ p : PlanarVagueMeasure,Real.exp (-(∑ i,t i*p.measure.real (B i))) ∂unitPlanarPoissonLaw)=
      unitPlanarPoissonLaplace (planarWindowStep B t) := by
  let K := ⋃ i,cthickening 1 (B i)
  let A := ∑ i,t i
  let F (n : ℕ) (w : ℂ) := ∑ i,t i*compactWindowProbe (hB i) n w
  let G := planarWindowStep B t
  have hK : IsCompact K := isCompact_iUnion fun i ↦ (hB i).cthickening
  have hCont (n : ℕ) : Continuous (F n) := continuous_finsetSum _ fun i _ ↦
    (compactWindowProbe (hB i) n).continuous.const_mul (t i)
  have hNonneg (n : ℕ) (w : ℂ) : 0≤F n w := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ht i) (compactWindowProbe_nonneg (hB i) n w)
  have hLe (n : ℕ) (w : ℂ) : F n w≤A :=
    Finset.sum_le_sum (fun i _ ↦ mul_le_of_le_one_right (ht i) (compactWindowProbe_le_one (hB i) n w))
  have hOut (n : ℕ) (w : ℂ) (hw : w∉K) : F n w=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [compactWindowProbe_eq_zero_of_notMem_cthickening (hB i) n (fun h ↦ hw (mem_iUnion.mpr ⟨i,h⟩)),mul_zero]
  have hSupport (n : ℕ) : HasCompactSupport (F n) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun w hw ↦ by by_contra! hn; exact hw (hOut n w hn)) hK.isClosed)
  have hPoint (w : ℂ) : Tendsto (fun n ↦ F n w) atTop (𝓝 (G w)) :=
    tendsto_finsetSum _ fun i _ ↦ (tendsto_compactWindowProbe (hB i) w).const_mul (t i)
  let f (n : ℕ) : PlanarLaplaceTest := ⟨⟨⟨F n,hCont n⟩,hSupport n⟩,hNonneg n⟩
  have hDom (n : ℕ) (w : ℂ) : ‖F n w‖≤K.indicator (fun _ ↦ A) w := by
    rw [Real.norm_of_nonneg (hNonneg n w)]
    by_cases hw : w∈K
    · simpa only [Set.indicator_of_mem hw] using hLe n w
    · rw [Set.indicator_of_notMem hw,hOut n w hw]
  have hLhsPoint (p : PlanarVagueMeasure) :
      Tendsto (fun n ↦ (PlanarVagueMeasure.laplace p (f n):ℝ)) atTop
        (𝓝 (Real.exp (-(∑ i,t i*p.measure.real (B i))))) := by
    have hInt : Integrable (K.indicator (fun _ ↦ A)) p.measure :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
    have hLim := tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ A))
      (fun n ↦ (hCont n).aestronglyMeasurable) hInt (fun n ↦ ae_of_all _ (hDom n)) (ae_of_all _ hPoint)
    change Tendsto (fun n ↦ ∫ w,F n w ∂p.measure) atTop (𝓝 (∫ w,G w ∂p.measure)) at hLim
    rw [integral_planarWindowStep p.measure hB t] at hLim
    exact Real.continuous_exp.continuousAt.tendsto.comp hLim.neg
  have hLhs := tendsto_integral_of_dominated_convergence (μ:=(unitPlanarPoissonLaw:Measure PlanarVagueMeasure))
    (fun _ ↦ (1:ℝ))
    (fun n ↦ (continuous_subtype_val.comp ((continuous_apply (f n)).comp PlanarVagueMeasure.continuous_laplace)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun p ↦
      (by
        change ‖(PlanarVagueMeasure.laplace p (f n):ℝ)‖≤1
        rw [Real.norm_of_nonneg (PlanarVagueMeasure.laplace p (f n)).property.1]
        exact (PlanarVagueMeasure.laplace p (f n)).property.2)) (ae_of_all _ hLhsPoint)
  let E (n : ℕ) (w : ℂ) := 1-Real.exp (-F n w)
  have hECont (n : ℕ) : Continuous (E n) := continuous_const.sub (Real.continuous_exp.comp (hCont n).neg)
  have hEDom (n : ℕ) (w : ℂ) : ‖E n w‖≤K.indicator (1 : ℂ→ℝ) w := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNonneg n w))))]
    by_cases hw : w∈K
    · rw [Set.indicator_of_mem hw]
      exact sub_le_self _ (Real.exp_nonneg _)
    · rw [Set.indicator_of_notMem hw]
      simp only [hOut n w hw,neg_zero,Real.exp_zero,sub_self,le_rfl]
  have hERhs (w : ℂ) : Tendsto (fun n ↦ E n w) atTop (𝓝 (1-Real.exp (-G w))) :=
    tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp (hPoint w).neg)
  have hEI : Integrable (K.indicator (1 : ℂ→ℝ)) (volume : Measure ℂ) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hRhs' := tendsto_integral_of_dominated_convergence (K.indicator (1 : ℂ→ℝ))
    (fun n ↦ (hECont n).aestronglyMeasurable) hEI (fun n ↦ ae_of_all _ (hEDom n)) (ae_of_all _ hERhs)
  have hRhs : Tendsto (fun n ↦ unitPlanarPoissonLaplace (f n).val)
      atTop (𝓝 (unitPlanarPoissonLaplace G)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hRhs'.neg
  change Tendsto (fun n ↦ ∫ p,(PlanarVagueMeasure.laplace p (f n):ℝ) ∂unitPlanarPoissonLaw)
    atTop (𝓝 (∫ p : PlanarVagueMeasure,Real.exp (-(∑ i,t i*p.measure.real (B i))) ∂unitPlanarPoissonLaw)) at hLhs
  simp_rw [integral_unitPlanarPoissonLaw_laplace] at hLhs
  exact tendsto_nhds_unique hLhs hRhs

end NHBandPoisson
