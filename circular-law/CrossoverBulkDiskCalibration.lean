module

public import CrossoverBulkDiskMoments

/-! Disk counts determine all multipliers in the bulk factorial-density
shape, using the finite one-pin Jensen estimate and the center disk limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 9500000 in
theorem crossover_bulkMultipliers_eq_one_of_factorialShape
    {τ σ : ℝ} (hτ : 0<τ) (hσ : 0<σ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀))
    (θ : ℕ→ℝ) (hθ₀ : θ 0=1) (hθ : ∀ j,0≤θ (j+1))
    (hShape : ∀ j,TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ θ (j+1)*crossoverCenterCanonicalFactorialDensity j hσ x) atTop) :
    ∀ j,θ j=1 := by
  let ν := crossoverCenterPointProcessLaw hσ
  have hν : IsCrossoverCenterPointProcess σ ν := isCrossoverCenterPointProcessLaw hσ
  let μ (s : ℝ) (n : ℕ) := crossoverBulkDiskCountLaw (l n) (k n) (a n) (Real.sqrt s)
  let N (s : ℝ) (p : PlanarVagueMeasure) := planarVagueWindowCount (closedBall (0:ℂ) (Real.sqrt s)) p
  have hI (s : ℝ) (n j : ℕ) : Integrable (fun m : ℕ ↦ (m:ℝ)^j) (μ s n) :=
    integrable_crossoverBulkDiskCountLaw_pow _ _ _ _ _
  have hMom (s : ℝ) (j : ℕ) :
      Tendsto (fun n ↦ ∫ m : ℕ,(m.descFactorial (j+1):ℝ) ∂μ s n) atTop
        (𝓝 (θ (j+1)*(∫ p,((N s p).descFactorial (j+1):ℝ) ∂ν))) :=
    tendsto_crossoverBulkDiskCountLaw_factorial_of_shape hσ (Real.sqrt_nonneg s) hν
      l k hk a j (θ (j+1)) (hθ j) (hShape j)
  have hMean (s : ℝ) (hs : 0<s) : Tendsto (fun n ↦ ∫ m : ℕ,(m:ℝ) ∂μ s n) atTop (𝓝 s) := by
    simpa only [Real.sq_sqrt hs.le] using
      tendsto_crossoverBulkDiskCountLaw_mean hτ (Real.sqrt_pos.mpr hs) l k hl hk hLen hA a a₀ ha₀ ha
  have hΘ₁ : θ 1=1 := by
    have hMean₀ : (∫ p,(N 1 p:ℝ) ∂ν)=1 := by
      have hEq : (∫ p,(N 1 p:ℝ) ∂ν)=(∫ p : PlanarVagueMeasure,p.measure.real (closedBall (0:ℂ) 1) ∂ν) := by
        apply integral_congr_ae
        filter_upwards [hν.ae_windowMass_eq_count hσ (B:=closedBall (0:ℂ) 1)
          measurableSet_closedBall isBounded_closedBall] with p hp
        simpa only [N,Real.sqrt_one] using hp
      rw [hEq,hν.integral_closedBallMass hσ zero_lt_one,one_pow]
    have h := hMom 1 0
    simp only [zero_add,Nat.descFactorial_one,hMean₀,mul_one] at h
    exact tendsto_nhds_unique h (hMean 1 zero_lt_one)
  obtain ⟨_,_,hLog,hFac,hBd,hVar⟩ := hν.tendsto_largeDiskCounts hσ
  let A (s : ℝ) := 2*(∫ z,logarithmicDiskWeight (Real.sqrt s) z*crossoverCenterReducedPalmDensity hσ z)
  let B (s : ℝ) := ∫ p,((N s p).descFactorial 2:ℝ) ∂ν
  have hB : Tendsto (fun s ↦ B s/s^2) atTop (𝓝 1) := by
    refine ((hFac 2).comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    change B s/((Real.sqrt s)^2)^2=B s/s^2
    rw [Real.sq_sqrt hs]
  have hV : ∀ᶠ s in atTop,0≤θ 2*B s+s-s^2 := by
    apply crossover_bulk_countVariance_nonneg_of_factorialLimits μ (fun _ _ m ↦ m) (θ 2) B hI
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      simpa only [integral_div,div_self hs.ne'] using (hMean s hs).div_const s
    · exact .of_forall fun s ↦ by
        simpa only [integral_div,mul_div_assoc,B] using (hMom s 1).div_const (s^2)
  let M n := bandSpectralFactorialIntensity (matrixLaw (1+k n) (l n+1)) 2
    (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))) (a n)
  let F n := crossoverBulkFiniteFactorialDensity (l n) (k n) 2 (a n)
  have hJ := exists_crossoverBulk_logarithmicPairBound hτ l k hl hk hLen hA a a₀ ha₀ ha
    (fun R ↦ θ 2*(2*(∫ z,logarithmicDiskWeight R z*crossoverCenterReducedPalmDensity hσ z))) (fun R hR ↦ by
      exact tendsto_lintegral_crossoverPalmLogTest_of_factorialShape hσ hR M F (θ 2)
        (.of_forall fun n ↦ crossoverBulkFiniteFactorialDensity_nonneg _ _ _ _)
        (.of_forall fun n ↦ measurable_crossoverBulkFiniteFactorialDensity _ _ _ _)
        (hShape 1) ((hk.eventually_ge_atTop 2).mono fun n hn g hg _ ↦
          lintegral_crossoverBulkFiniteFactorialDensity _ _ _ _ (hn.trans (Nat.le_add_left _ _)) g hg))
  obtain ⟨C,D,hJ⟩ := hJ
  have hΘ₂ : θ 2=1 := by
    let E (s : ℝ) := C*Real.sqrt s+D
    have hInv : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hE : Tendsto (fun s ↦ E s/s) atTop (𝓝 0) := by
      have h := ((hInv.comp Real.tendsto_sqrt_atTop).const_mul C).add (hInv.const_mul D)
      simp only [Function.comp_apply,mul_zero,add_zero] at h
      refine h.congr fun s ↦ ?_
      unfold E
      rw [add_div,mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv D]
    refine crossover_pairMultiplier_eq_one A B E (θ 2) hLog hB hE ?_ hV
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have h := hJ (Real.sqrt s) (Real.sqrt_pos.mpr hs)
    simpa only [A,E,Real.sq_sqrt hs.le,add_assoc] using h
  have hCenter (s : ℝ) (j : ℕ) : Integrable (fun p ↦ (N s p:ℝ)^j) (ν:Measure PlanarVagueMeasure) := by
    refine (hν.integrable_windowMass_pow hσ (B:=closedBall (0:ℂ) (Real.sqrt s))
      measurableSet_closedBall isBounded_closedBall j).congr ?_
    exact (hν.ae_windowMass_eq_count hσ (B:=closedBall (0:ℂ) (Real.sqrt s)) measurableSet_closedBall
      isBounded_closedBall).mono fun p hp ↦ congrArg (fun t : ℝ ↦ t^j) hp.symm
  refine crossover_allRankMultipliers_eq_one_of_diskFactorialLimits
    (fun _ ↦ (ν:Measure PlanarVagueMeasure)) μ N (fun _ _ m ↦ m) θ
    (fun _ ↦ measurable_planarVagueWindowCount measurableSet_closedBall) (fun _ _ ↦ measurable_id)
    hCenter hI ?_ ?_ ?_ ?_
  · intro j hj
    interval_cases j
    · exact hθ₀
    · exact hΘ₁
    · exact hΘ₂
  · intro j
    obtain ⟨K,hK,hB⟩ := hBd j
    refine ⟨K,hK,?_⟩
    filter_upwards [Real.tendsto_sqrt_atTop.eventually hB,eventually_ge_atTop (0:ℝ)] with s hs hs₀
    change (∫ p,((N s p:ℝ)/(Real.sqrt s)^2)^j ∂ν)≤K at hs
    rwa [Real.sq_sqrt hs₀] at hs
  · refine (hVar.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    change (∫ p,((N s p:ℝ)/(Real.sqrt s)^2-1)^2 ∂ν)=_
    rw [Real.sq_sqrt hs]
  · intro j
    cases j with
    | zero => exact .of_forall fun s ↦ by simp [hθ₀]
    | succ j =>
      exact .of_forall fun s ↦ by simpa only [integral_div,mul_div_assoc] using (hMom s j).div_const (s^(j+1))

end NHBandPoisson
