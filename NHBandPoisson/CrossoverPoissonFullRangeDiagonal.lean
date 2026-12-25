module

public import NHBandPoisson.CrossoverCenterAspectContinuity
public import NHBandPoisson.PoissonFullRangeReduction

/-! Corollary 16.2, Step 2. A single bounded continuous test at a time
suffices for the diagonal argument. The approximating rings can even be
chosen in (6.3), with their centers identically zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem exists_crossoverCenter_ring_approximation {τ : ℝ} (hτ : 0<τ)
    (f : BoundedContinuousFunction PlanarVagueMeasure ℝ) (m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ W L : ℕ, 1≤W ∧ m≤W ∧ 4≤L ∧ |(L:ℝ)/W-τ|<ε ∧
      Real.sqrt (τ/2)≤poissonAspectRoot W L ∧ poissonAspectRoot W L^3≤(W:ℝ) ∧
      |(∫ p,f p ∂scaledBandSpectralPointProcessLaw (matrixLaw W L)
        (Real.sqrt ((W*L:ℕ):ℝ)) 0) - (∫ p,f p ∂crossoverCenterPointProcessLaw hτ)|<ε := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l j := 1+L j
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun j ↦ (l j+1:ℝ)/(((1+id j:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  have hWeak := (isCrossoverCenterPointProcessLaw hτ l id hl tendsto_id hA).1
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hW : Tendsto (fun j : ℕ ↦ ((1+j:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) tendsto_id)
  obtain ⟨j,hj,hj',hLow,hHigh,hWide,hClose,hTest⟩ := (show ∀ᶠ j in atTop,
      m≤j ∧ 3≤l j ∧ τ/2<(l j+1:ℝ)/((1+j:ℕ):ℝ) ∧ (l j+1:ℝ)/((1+j:ℕ):ℝ)<τ+1 ∧
      Real.sqrt (τ+1)^3≤((1+j:ℕ):ℝ) ∧ |(l j+1:ℝ)/((1+j:ℕ):ℝ)-τ|<ε ∧
      |(∫ p,f p ∂crossoverCenterSpectralLaw (l j) j) - (∫ p,f p ∂crossoverCenterPointProcessLaw hτ)|<ε from by
    filter_upwards [eventually_ge_atTop m,hl.eventually_ge_atTop 3,
      hA.eventually_const_lt (half_lt_self hτ),hA.eventually_lt_const (lt_add_one τ),
      hW.eventually_ge_atTop (Real.sqrt (τ+1)^3),Metric.tendsto_nhds.mp hA ε hε,
      Metric.tendsto_nhds.mp hF ε hε] with j a b c d e g i
    exact ⟨a,b,c,d,e,by simpa only [Real.dist_eq,id_eq] using g,
      by simpa only [Real.dist_eq,id_eq] using i⟩).exists
  have hw : 1≤1+j := by omega
  have hroot : poissonAspectRoot (1+j) (l j+1) = Real.sqrt ((l j+1:ℝ)/((1+j:ℕ):ℝ)) := by
    have he := poissonAspectRoot_sq hw (l j+1)
    rw [Nat.cast_add (l j),Nat.cast_one] at he
    rw [← he,Real.sqrt_sq (poissonAspectRoot_pos hw (by omega)).le]
  refine ⟨1+j,l j+1,hw,by omega,by omega,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using hClose
  · rw [hroot]
    exact Real.sqrt_le_sqrt hLow.le
  · rw [hroot]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hHigh.le) 3).trans hWide
  · rw [Nat.mul_comm,Nat.cast_mul,Nat.cast_add (l j),Nat.cast_one]
    exact hTest

/-- Taking the aspect ratio to infinity needs matrix convergence at
zero only, and only on the slow side of the partition scale split. -/
theorem tendsto_crossoverCenterPointProcessLaw_of_nearOrigin
    {P : ProbabilityMeasure PlanarVagueMeasure}
    (hZero : ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto W atTop atTop →
      Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop →
      (∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) →
      Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
        (Real.sqrt ((W n*L n:ℕ):ℝ)) 0) atTop (𝓝 P))
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let e (n : ℕ) := ((n:ℝ)+1)⁻¹
  have he (n : ℕ) : 0<e n := by unfold e; positivity
  have he₀ : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  choose W L hw hm hl _ hLow hNear hClose using fun n ↦
    exists_crossoverCenter_ring_approximation (hτ n) f n (he n)
  have hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop := by
    refine tendsto_atTop_mono hLow (Real.tendsto_sqrt_atTop.comp ?_)
    simpa only [div_eq_mul_inv,mul_comm] using ht.const_mul_atTop (by norm_num : (0:ℝ)<2⁻¹)
  have h := hZero W L hw hl (tendsto_atTop_mono hm tendsto_id) hb hNear
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  have hDiff : Tendsto (fun n ↦ (∫ p,f p ∂scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
      (Real.sqrt ((W n*L n:ℕ):ℝ)) 0) - (∫ p,f p ∂crossoverCenterPointProcessLaw (hτ n))) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (hClose n).le) he₀
  simpa only [sub_sub_cancel,sub_zero] using hF.sub hDiff

theorem tendsto_crossoverCenterPointProcessLaw_poisson_of_fullRange
    (hLap : PoissonFullRangeLaplace) (hDensity : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n) (ht : Tendsto τ atTop atTop) :
    Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) := by
  refine tendsto_crossoverCenterPointProcessLaw_of_nearOrigin ?_ τ hτ ht
  intro W L hW hL hGrow hb _
  have hz : (0:ℂ)∈bulk (1/2) := by change ‖(0:ℂ)‖^2≤1-1/2; norm_num
  have hs : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,poissonAspectRoot,inv_div] using tendsto_inv_atTop_zero.comp hb
  exact tendsto_sqrtSizePoisson_fullRange hLap hDensity (δ:=1/2) (by norm_num) (by norm_num)
    hW (fun n ↦ le_trans (by decide : 1≤4) (hL n)) (z:=fun _ ↦ 0) (fun _ ↦ hz) hGrow hs

end NHBandPoisson
