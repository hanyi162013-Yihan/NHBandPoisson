module

public import NHBandPoisson.IndependentEmpiricalConcentration
public import NHBandPoisson.IndependentBandEmpiricalPoisson
public import NHBandPoisson.BulkRingLaplaceQuarterRootRate

/-! Empirical Laplace observables of independently sampled matrices have
a sampling error and a separate average finite-size Poisson bias. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BigOperators

namespace NHBandPoisson

def bulkUnfoldedLaplaceValue {W L : ℕ} (z : ℂ) (f : ℂ→ℝ) (A : BandMatrix W L) : ℝ :=
  Real.exp (-(∑ j,f ((Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z):ℂ)*(orderedEigenvalues A j-z))))

theorem measurable_bulkUnfoldedLaplaceValue {W L : ℕ} (z : ℂ) {f : ℂ→ℝ} (hf : Measurable f) :
    Measurable (bulkUnfoldedLaplaceValue (W:=W) (L:=L) z f) := by
  unfold bulkUnfoldedLaplaceValue
  refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
  exact Finset.measurable_fun_sum _ fun j _ ↦
    hf.comp (((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _)

theorem bulkUnfoldedLaplaceValue_mem_Icc {W L : ℕ} (z : ℂ) {f : ℂ→ℝ}
    (hf : ∀ w,0≤f w) (A : BandMatrix W L) : bulkUnfoldedLaplaceValue z f A∈Icc (0:ℝ) 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ hf _))⟩

theorem unitPlanarPoissonLaplace_mem_Icc {f : ℂ→ℝ} (hf : ∀ w,0≤f w) :
    unitPlanarPoissonLaplace f∈Icc (0:ℝ) 1 := by
  refine ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun w ↦ ?_))⟩
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf w)))

def BulkIndependentEmpiricalLaplaceRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
        ∀ (f : ℕ→ℂ→ℝ) (K : ℕ→ℝ≥0),(∀ n,LipschitzWith (K n) (f n)) →
          (∀ n,HasCompactSupport (f n)) → (∀ n w,0≤f n w) → (∀ n w,f n w≠0 → ‖w‖<R) →
          ∃ J : ℕ,∀ᵐ A ∂independentBandMatrixLaw μ W L,∀ᶠ n in atTop,
            |(∑ i∈Finset.range n,bulkUnfoldedLaplaceValue (z i) (f i) (A i))/(n:ℝ)-
              (∑ i∈Finset.range n,unitPlanarPoissonLaplace (f i))/(n:ℝ)|≤
              empiricalFluctuationRadius n+
                ((J:ℝ)+∑ i∈Finset.range n,
                  C*(1+(K i:ℝ)+(∫ w,f i w))*poissonBandwidthRatio (W i) (W i*L i)^(1/4:ℝ))/(n:ℝ)

theorem bulkIndependentEmpiricalLaplaceRate_of_quarterRoot
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRate : BulkLaplaceQuarterRootRate
      (fun W L z f ↦ ∫ A,bulkUnfoldedLaplaceValue z f A ∂μ W L)) :
    BulkIndependentEmpiricalLaplaceRate μ := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRate⟩ := hRate δ R hδ hδ' hR
  refine ⟨C,hC,?_⟩
  intro W L hW hL hN hScale z hz f K hK hCpt hf hSupp
  let P := independentBandMatrixLaw μ W L
  let F (i : ℕ) := bulkUnfoldedLaplaceValue (W:=W i) (L:=L i) (z i) (f i)
  let X (i : ℕ) (A : ∀ j,BandMatrix (W j) (L j)) := F i (A i)
  let m (i : ℕ) := unitPlanarPoissonLaplace (f i)
  let d (i : ℕ) := C*(1+(K i:ℝ)+(∫ w,f i w))*poissonBandwidthRatio (W i) (W i*L i)^(1/4:ℝ)
  have hF i : Measurable (F i) := measurable_bulkUnfoldedLaplaceValue (z i) (hK i).continuous.measurable
  have hX i : Measurable (X i) := (hF i).comp (measurable_pi_apply i)
  have hIn i A : X i A∈Icc (0:ℝ) 1 := bulkUnfoldedLaplaceValue_mem_Icc (z i) (hf i) (A i)
  have hm i : m i∈Icc (0:ℝ) 1 := unitPlanarPoissonLaplace_mem_Icc (hf i)
  have hd i : 0≤d i := by
    unfold d
    exact mul_nonneg (by
      have h : 0≤(∫ w : ℂ,f i w) := integral_nonneg (hf i)
      positivity) (Real.rpow_nonneg (poissonBandwidthRatio_nonneg (W i) (by
        exact Nat.mul_pos (Nat.succ_le_iff.mp (hW i)) ((by decide : 0<4).trans_le (hL i)))) _)
  have hMean i : (∫ A,X i A ∂P)=∫ A,F i A ∂μ (W i) (L i) := by
    change (∫ A,F i (A i) ∂P)=_
    have hEval : P.map (fun A ↦ A i)=μ (W i) (L i) := Measure.infinitePi_map_eval _ i
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hF i).aestronglyMeasurable,hEval]
  have hBias : ∀ᶠ i in atTop,|(∫ A,X i A ∂P)-m i|≤d i := by
    filter_upwards [hRate W L hW hL hN hScale] with i hi
    rw [hMean]
    exact hi (z i) (hz i) (hK i) (hCpt i) (hf i) (hSupp i)
  exact ae_eventually_abs_empiricalMean_sub_model_le_of_eventually P X hX hIn
    (iIndepFun_infinitePi hF) m d hm hd hBias

end NHBandPoisson
