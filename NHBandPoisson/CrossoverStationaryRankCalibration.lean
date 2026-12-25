module

public import NHBandPoisson.CrossoverAllRankCalibration
public import NHBandPoisson.CrossoverCenterSecondFactorial
public import NHBandPoisson.CrossoverStationaryDiskMoments

/-! Under the stationary center disk limit, a local test moment at
each rank supplies all moment inputs to the bulk calibration. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric
open scoped Topology CompactlySupported

namespace NHBandPoisson

private theorem crossover_cast_descFactorial_two (n : ℕ) :
    (n.descFactorial 2:ℝ)=(n:ℝ)*((n:ℝ)-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show (2:ℕ)=1+1 by decide,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
      Nat.cast_sub (Nat.succ_le_succ (Nat.zero_le n)),Nat.cast_one,mul_comm]

set_option maxHeartbeats 2400000 in
theorem tendsto_crossover_centerCount_secondFactorial
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hCount : ∀ R,MemLp (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)) 2 ν)
    (hMean : ∀ R>0,(∫ x : PlanarVagueMeasure,x.measure.real (closedBall (0:ℂ) R) ∂ν)=R^2)
    (hLimit : Tendsto (fun R : ℝ ↦ (R^2)⁻¹ • (hCount R).toLp
      (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 ν (1:ℝ))))
    (N₀ : ℝ→PlanarVagueMeasure→ℕ)
    (hNat : ∀ s,∀ᵐ x ∂ν,(N₀ s x:ℝ)=x.measure.real (closedBall (0:ℂ) (Real.sqrt s))) :
    Tendsto (fun s ↦ (∫ x,((N₀ s x).descFactorial 2:ℝ) ∂ν)/s^2) atTop (𝓝 (1:ℝ)) := by
  refine (tendsto_crossover_diskSecondFactorial_of_L2
    (fun R (x : PlanarVagueMeasure) ↦ x.measure.real (closedBall (0:ℂ) R)) hCount hMean hLimit).congr fun s ↦ ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hNat s] with x hx
  rw [crossover_cast_descFactorial_two,hx]

set_option maxHeartbeats 6500000 in
theorem crossover_allRankMultipliers_eq_one_of_stationary_center
    {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure PlanarVagueMeasure} [IsProbabilityMeasure ν]
    (hν : ∀ a : ℂ,ν.map (PlanarVagueMeasure.translate a)=ν)
    (f : C_c(ℂ,ℝ)) (hf : ∀ z,0≤f z) (hOne : (∫ z : ℂ,f z)=1)
    {r : ℝ} (hr : 0≤r) (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0)
    (hMoment : ∀ j : ℕ,Integrable (fun p : PlanarVagueMeasure ↦ (p.testIntegral f)^j) ν)
    (hCount : ∀ R,MemLp (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)) 2 ν)
    (hLimit : Tendsto (fun R : ℝ ↦ (R^2)⁻¹ • (hCount R).toLp
      (fun x : PlanarVagueMeasure ↦ x.measure.real (closedBall (0:ℂ) R)))
      atTop (𝓝 (Lp.const 2 ν (1:ℝ))))
    (N₀ : ℝ→PlanarVagueMeasure→ℕ) (hN₀ : ∀ s,Measurable (N₀ s))
    (hNat : ∀ s,∀ᵐ x ∂ν,(N₀ s x:ℝ)=x.measure.real (closedBall (0:ℂ) (Real.sqrt s)))
    (μ : ℝ→ℕ→Measure Ω) [∀ s n,IsProbabilityMeasure (μ s n)]
    (N : ℝ→ℕ→Ω→ℕ) (θ : ℕ→ℝ)
    (hN : ∀ s n,Measurable (N s n))
    (hI : ∀ s n j,Integrable (fun x ↦ (N s n x:ℝ)^j) (μ s n))
    (hLow : ∀ j≤2,θ j=1)
    (hCompare : ∀ j : ℕ,∀ᶠ s in atTop,
      Tendsto (fun n ↦ ∫ x,((N s n x).descFactorial j:ℝ)/s^j ∂μ s n) atTop
        (𝓝 (θ j*(∫ x,((N₀ s x).descFactorial j:ℝ)/s^j ∂ν)))) : ∀ m,θ m=1 := by
  let K (R : ℝ) (x : PlanarVagueMeasure) := x.measure.real (closedBall (0:ℂ) R)
  have hNat' (s : ℝ) : ∀ᵐ x ∂ν,(N₀ s x:ℝ)=K (Real.sqrt s) x := hNat s
  have hI₀ (s : ℝ) (j : ℕ) : Integrable (fun x ↦ (N₀ s x:ℝ)^j) ν := by
    refine (integrable_crossover_stationary_diskCount_pow hν f hf hOne hr hSupport j
      (hMoment j) (Real.sqrt s)).congr ?_
    filter_upwards [hNat' s] with x hx
    rw [hx]
  have hBound (j : ℕ) : ∃ C≥(0:ℝ),∀ᶠ s in atTop,(∫ x,((N₀ s x:ℝ)/s)^j ∂ν)≤C := by
    let C := (4*Real.pi)^j*(∫ p : PlanarVagueMeasure,(p.testIntegral f)^j ∂ν)
    refine ⟨C,mul_nonneg (by positivity) (integral_nonneg fun x ↦ pow_nonneg (integral_nonneg hf) j),?_⟩
    have hR := (eventually_crossover_stationary_diskCount_pow_div_le hν f hf hOne hr hSupport j
      (hMoment j)).mono fun _ h ↦ h.2
    filter_upwards [Real.tendsto_sqrt_atTop.eventually hR,eventually_ge_atTop (0:ℝ)] with s hs hs₀
    change (∫ x,(K (Real.sqrt s) x/(Real.sqrt s)^2)^j ∂ν)≤C at hs
    rw [Real.sq_sqrt hs₀] at hs
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
    filter_upwards [hNat' s] with x hx
    rw [hx]
  have hVar : Tendsto (fun s ↦ ∫ x,((N₀ s x:ℝ)/s-1)^2 ∂ν) atTop (𝓝 0) := by
    refine (tendsto_crossover_diskVariance_of_L2 K hCount hLimit).congr fun s ↦ ?_
    apply integral_congr_ae
    filter_upwards [hNat' s] with x hx
    rw [hx]
  exact crossover_allRankMultipliers_eq_one_of_diskFactorialLimits
    (fun _ ↦ ν) μ N₀ N θ hN₀ hN hI₀ hI hLow hBound hVar hCompare


private theorem integral_crossover_centeredCount_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : Ω→ℕ) (h₁ : Integrable (fun x ↦ (N x:ℝ)) μ)
    (h₂ : Integrable (fun x ↦ (N x:ℝ)^2) μ) (s : ℝ) :
    (∫ x,((N x:ℝ)-s)^2 ∂μ)=(∫ x,((N x).descFactorial 2:ℝ) ∂μ)+
      (1-2*s)*(∫ x,(N x:ℝ) ∂μ)+s^2 := by
  let F (x : Ω) := ((N x).descFactorial 2:ℝ)
  let G (x : Ω) := (1-2*s)*(N x:ℝ)
  have hF : Integrable F μ := by
    have hEq : F=(fun x ↦ (N x:ℝ)^2)-(fun x ↦ (N x:ℝ)) := by
      funext x
      simp only [F,crossover_cast_descFactorial_two,Pi.sub_apply]
      ring
    rw [hEq]
    exact h₂.sub h₁
  have hG : Integrable G μ := h₁.const_mul (1-2*s)
  calc
    _ = ∫ x,F x+G x+s^2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        simp only [F,G,crossover_cast_descFactorial_two]
        ring
    _ = _ := by
      change (∫ x,(F+G) x+s^2 ∂μ)=_
      rw [integral_add (hF.add hG) (integrable_const (s^2))]
      simp only [Pi.add_apply]
      rw [integral_add hF hG]
      change (∫ x,F x ∂μ)+(∫ x,(1-2*s)*(N x:ℝ) ∂μ)+(∫ _ : Ω,s^2 ∂μ)=_
      simp only [integral_const_mul,integral_const,probReal_univ,one_smul,F]

set_option maxHeartbeats 3400000 in
theorem crossover_bulk_countVariance_nonneg_of_factorialLimits
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℝ→ℕ→Measure Ω)
    [∀ s n,IsProbabilityMeasure (μ s n)] (N : ℝ→ℕ→Ω→ℕ) (θ : ℝ) (B : ℝ→ℝ)
    (hI : ∀ s n j,Integrable (fun x ↦ (N s n x:ℝ)^j) (μ s n))
    (hOne : ∀ᶠ s in atTop,Tendsto (fun n ↦ ∫ x,(N s n x:ℝ)/s ∂μ s n) atTop (𝓝 1))
    (hTwo : ∀ᶠ s in atTop,Tendsto
      (fun n ↦ ∫ x,((N s n x).descFactorial 2:ℝ)/s^2 ∂μ s n) atTop (𝓝 (θ*(B s/s^2)))) :
    ∀ᶠ s in atTop,0≤θ*B s+s-s^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),hOne,hTwo] with s hs h₁ h₂
  have hMean : Tendsto (fun n ↦ ∫ x,(N s n x:ℝ) ∂μ s n) atTop (𝓝 s) := by
    have h := h₁.const_mul s
    simp only [integral_div,mul_one] at h
    refine h.congr fun n ↦ ?_
    field_simp [hs.ne']
  have hFactorial : Tendsto (fun n ↦ ∫ x,((N s n x).descFactorial 2:ℝ) ∂μ s n)
      atTop (𝓝 (θ*B s)) := by
    have h := h₂.const_mul (s^2)
    simp only [integral_div] at h
    have hEq : s^2*(θ*(B s/s^2))=θ*B s := by field_simp [hs.ne']
    rw [hEq] at h
    refine h.congr fun n ↦ ?_
    field_simp [hs.ne']
  have hVar : Tendsto (fun n ↦ ∫ x,((N s n x:ℝ)-s)^2 ∂μ s n) atTop (𝓝 (θ*B s+s-s^2)) := by
    have h := (hFactorial.add (hMean.const_mul (1-2*s))).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ s^2) atTop (𝓝 (s^2)))
    have hEq : θ*B s+(1-2*s)*s+s^2=θ*B s+s-s^2 := by ring
    rw [hEq] at h
    refine h.congr fun n ↦ ?_
    exact (integral_crossover_centeredCount_sq (N s n) (by simpa using hI s n 1) (hI s n 2) s).symm
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hVar
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

end NHBandPoisson
