module

public import NHBandPoisson.PoissonBorelWindowDirectLimit
public import NHBandPoisson.PoissonUnfoldedOpenWindowMeanLimit
public import NHBandPoisson.BoundedTestVariation
public import NHBandPoisson.LaplaceWindowStepStability
public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! The direct count proof recovers the full Laplace-functional
assertion of Theorem 1.4 by quantizing continuous tests. -/

@[expose] public section

open Filter MeasureTheory Metric Set Function
open scoped Topology ENNReal BigOperators CompactlySupported

namespace NHBandPoisson

def UnfoldedSpectralLaplaceLimit (M : ∀ W L : ℕ,Measure (BandMatrix W L)) (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n:ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ f : ℂ→ℝ,Continuous f → HasCompactSupport f → (∀ w,0≤f w) →
      TendstoUniformlyOn (fun n z ↦
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        ∫ A,Real.exp (-(∑ j,f ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂M (W n) (L n))
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)

set_option maxHeartbeats 1400000 in
/-- The count proof also applies to bounded Borel tests with bounded
support, including restrictions of continuous tests to Borel sets. -/
theorem tendstoUniformlyOn_unfoldedBorelLaplace_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    {f : ℂ→ℝ} (hf : Measurable f) (hf₀ : ∀ w,0≤f w)
    {R : ℝ} (hR : 0≤R) (hOut : ∀ w∉closedBall (0:ℂ) R,f w=0)
    (hBound : BddAbove (f '' closedBall (0:ℂ) R)) :
    TendstoUniformlyOn (fun n z ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
      ∫ A,Real.exp (-(∑ j,f ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂M (W n) (L n))
      (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) := by
  let K := closedBall (0:ℂ) R
  let V := (volume : Measure ℂ).real K
  have hV : 0≤V := measureReal_nonneg
  have hK : MeasurableSet K := measurableSet_closedBall
  have hKFin : (volume : Measure ℂ) K≠∞ := (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
  let s (n : ℕ) (z : ℂ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε/(4*(2*V+2))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨k,B,t,hB,hBK,ht,hApp⟩ := exists_planarWindowStep_uniform_approximation_of_measurable hf hf₀ hK hBound hη hOut
  let g := planarWindowStep B t
  have hg : Measurable g := measurable_planarWindowStep hB t
  have hg₀ (w : ℂ) : 0≤g w := planarWindowStep_nonneg B ht w
  have hBb (i : Fin k) : Bornology.IsBounded (B i) :=
    (isCompact_closedBall (0:ℂ) R).isBounded.subset (hBK i)
  let P (n : ℕ) (z : ℂ) := scaledBandWindowCountVectorLaw (M (W n) (L n)) (s n z) z B
  let Q := PlanarPoissonSample.borelWindowCountVectorLaw B
  let : ∀ n z,IsProbabilityMeasure (P n z) := fun n z ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw _ _ _ hB
  let : IsProbabilityMeasure Q := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hB
  let H (a : Fin k→ℕ) := Real.exp (-(∑ i,t i*(a i:ℝ)))
  have hH : Measurable H := Measurable.of_discrete
  have hH₀ (a : Fin k→ℕ) : 0≤H a := Real.exp_nonneg _
  have hH₁ (a : Fin k→ℕ) : H a≤1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i) (Nat.cast_nonneg _)))
  have hStep := tendstoUniformlyOn_unitIntervalIntegral_of_eventVariation P Q
    (hCounts δ hδ hδ' W L hW hL hN hScale k B hB hBb) hH hH₀ hH₁
  have hPQ (n : ℕ) (z : ℂ) :
      (∫ A,Real.exp (-(∑ j,g ((s n z:ℂ)*(orderedEigenvalues A j-z)))) ∂M (W n) (L n))=
        ∫ a,H a ∂P n z :=
    integral_scaledLaplace_windowStep_eq_countLaw _ _ _ hB t
  have hQ : (∫ a,H a ∂Q)=unitPlanarPoissonLaplace g :=
    PlanarPoissonSample.integral_borelWindowCountVectorLaw_laplace hB hBb t ht
  have hError : η*(V+1)+η*V<ε/4 := by
    rw [show η*(V+1)+η*V=(2*V+1)*η by ring]
    unfold η
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0<4*(2*V+2))]
    nlinarith
  have hLimitErr : dist (unitPlanarPoissonLaplace f) (unitPlanarPoissonLaplace g)≤η*V := by
    rw [Real.dist_eq]
    exact abs_unitPlanarPoissonLaplace_sub_le_of_window hf hg hf₀ hg₀ hK hKFin hOut hApp
  have hMass := hMean δ hδ hδ' W L hW hL hN hScale R 1 hR zero_lt_one
  filter_upwards [hMass,Metric.tendstoUniformlyOn_iff.mp hStep (ε/2) (by positivity)] with n hMassN hSN z hz
  let Lf := ∫ A,Real.exp (-(∑ j,f ((s n z:ℂ)*(orderedEigenvalues A j-z)))) ∂M (W n) (L n)
  let Lg := ∫ A,Real.exp (-(∑ j,g ((s n z:ℂ)*(orderedEigenvalues A j-z)))) ∂M (W n) (L n)
  have hClose := hSN z hz
  rw [← hPQ n z,hQ] at hClose
  have hExpected : (∫ A,(scaledBandWindowCount (s n z) z K A:ℝ) ∂M (W n) (L n))≤V+1 := by
    have he := hMassN z hz K hK Subset.rfl
    dsimp only at he
    have hh := (abs_lt.mp he).2
    change (∫ A,(scaledBandWindowCount (s n z) z K A:ℝ) ∂M (W n) (L n))-V<1 at hh
    linarith
  have hFiniteErr : dist Lg Lf≤η*(V+1) := by
    rw [dist_comm,Real.dist_eq]
    exact (abs_integral_scaledLaplace_sub_le_of_window (M (W n) (L n)) (s n z) z
      hf hg hf₀ hg₀ hK hApp).trans (mul_le_mul_of_nonneg_left hExpected hη.le)
  change dist (unitPlanarPoissonLaplace f) Lf<ε
  calc
    _≤dist (unitPlanarPoissonLaplace f) (unitPlanarPoissonLaplace g)+
        (dist (unitPlanarPoissonLaplace g) Lg+dist Lg Lf) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _<ε := by
      change dist (unitPlanarPoissonLaplace g) Lg<ε/2 at hClose
      linarith

theorem unfoldedSpectralLaplaceLimit_of_counts_and_mean
    (M : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (M W L)]
    {ν : ℕ→ℂ→ℝ} (hCounts : BulkPoissonBorelWindowCountVariationLimit M ν)
    (hMean : UnfoldedWindowMeanLimit M ν) :
    UnfoldedSpectralLaplaceLimit M ν := by
  intro δ hδ hδ' W L hW hL hN hScale f hf hCpt hf₀
  obtain ⟨R,hR,hSupp⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  have hOut (w : ℂ) (hw : w∉closedBall (0:ℂ) R) : f w=0 := by
    by_contra hn
    exact hw (ball_subset_closedBall (hSupp (subset_tsupport _ (mem_support.mpr hn))))
  exact tendstoUniformlyOn_unfoldedBorelLaplace_of_counts_and_mean M hCounts hMean hδ hδ' W L
    hW hL hN hScale hf.measurable hf₀ hR.le hOut
    ((isCompact_closedBall (0:ℂ) R).bddAbove_image hf.continuousOn)

theorem theorem1_4_of_direct_counts
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    Theorem1_4 := by
  have hLap := unfoldedSpectralLaplaceLimit_of_counts_and_mean matrixLaw
    (bulkPoissonBorelWindowCountVariation_direct_of_bulkLower hLower)
    (unfoldedRingWindowMeanLimit_of_bulkLower hLower)
  refine ⟨bulkMeanDensityLimit,isBulkMeanDensity_bulkMeanDensityLimit,?_⟩
  exact fun δ hδ hδ' ↦ ⟨hLower δ hδ hδ',hLap δ hδ hδ'⟩

theorem openChainPoissonLimit_of_direct_counts
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    OpenChainPoissonLimit bulkMeanDensityLimit := by
  have hLap := unfoldedSpectralLaplaceLimit_of_counts_and_mean openMatrixLaw
    (openBulkPoissonBorelWindowCountVariation_direct_of_bulkLower hLower)
    (unfoldedOpenWindowMeanLimit_of_bulkLower hLower)
  intro δ hδ hδ' W L hW hL hN hScale
  have hU := hLap δ hδ hδ' W L hW hL hN hScale
  refine ⟨hU,?_⟩
  intro z hz
  apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
  intro f
  simp_rw [integral_openSpectralPointProcessLaw_laplace,integral_unitPlanarPoissonLaw_laplace]
  have he := hU f.val f.val.continuous f.val.hasCompactSupport f.property
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hn
  rw [dist_comm]
  exact hn (z n) (hz n)

end NHBandPoisson
