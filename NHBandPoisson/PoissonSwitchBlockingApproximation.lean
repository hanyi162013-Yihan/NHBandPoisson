module

public import NHBandPoisson.PoissonSeparatedBlockApproximation
public import NHBandPoisson.PoissonSwitchBlockingScale
public import NHBandPoisson.PoissonSwitchMacroscopicCovariance

/-! On the chosen growing scale the normalized switch count and a
sum of independent clipped block counts have vanishing variance of
their difference on a coupling. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

abbrev PoissonSwitchBlockState (n : ℕ) := Fin (n^6) → FinitePlanarPoisson.State

def poissonSwitchBlockingStart (n : ℕ) (i : Fin (n^6)) (j : Fin (n^2)) : ℝ :=
  (separatedUnitBlockIndex (2*n+4) i j:ℝ)

def poissonSwitchBlockingIntensity (n : ℕ) (i : Fin (n^6)) : Measure ℂ :=
  volume.restrict (poissonUnitBlockDisk (poissonSwitchBlockingStart n i) n)

instance (n : ℕ) (i : Fin (n^6)) : IsFiniteMeasure (poissonSwitchBlockingIntensity n i) := by
  constructor
  rw [poissonSwitchBlockingIntensity,Measure.restrict_apply_univ]
  exact FinitePlanarPoisson.boundedWindow_volume_lt_top (isBounded_poissonUnitBlockDisk _ _)

def poissonSwitchBlockingMeasure (n : ℕ) : Measure (PoissonSwitchBlockState n) :=
  Measure.pi (fun i ↦ stateLaw (poissonSwitchBlockingIntensity n i))

instance (n : ℕ) : IsProbabilityMeasure (poissonSwitchBlockingMeasure n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun i ↦ stateLaw (poissonSwitchBlockingIntensity n i)))

def poissonLineSwitchCountScaled (r : ℝ) (p : State) : ℝ :=
  (Real.sqrt r)⁻¹ * poissonLineSwitchCountReal r p

theorem measurable_poissonLineSwitchCountScaled (r : ℝ) :
    Measurable (poissonLineSwitchCountScaled r) :=
  ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal).const_mul _

theorem memLp_poissonLineSwitchCountScaled {r : ℝ} (hr : 0 ≤ r) :
    MemLp (poissonLineSwitchCountScaled r) 2 law :=
  (memLp_poissonLineSwitchCountReal hr).const_mul _

theorem variance_poissonLineSwitchCountScaled {r : ℝ} (hr : 0 ≤ r) :
    Var[poissonLineSwitchCountScaled r;law] = Var[poissonLineSwitchCountReal r;law]/r := by
  unfold poissonLineSwitchCountScaled
  rw [variance_const_mul,inv_pow,Real.sq_sqrt hr,div_eq_mul_inv,mul_comm]

def poissonSwitchBlockingScaledWindow (n : ℕ) (i : Fin (n^6)) (q : FinitePlanarPoisson.State) : ℝ :=
  (Real.sqrt (poissonSwitchBlockingLength n:ℝ))⁻¹ *
    clippedPoissonSwitchBlock (poissonSwitchBlockingStart n i) n n q

theorem measurable_poissonSwitchBlockingScaledWindow (n : ℕ) (i : Fin (n^6)) :
    Measurable (poissonSwitchBlockingScaledWindow n i) :=
  (measurable_clippedPoissonSwitchBlock _ _ _).const_mul _

theorem poissonSwitchBlockingScaledWindow_mem_Icc (n : ℕ) (i : Fin (n^6)) (q : FinitePlanarPoisson.State) :
    poissonSwitchBlockingScaledWindow n i q ∈ Icc 0 (n:ℝ)⁻¹ := by
  have hN : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 i
  have hNP : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h := clippedPoissonSwitchBlock_mem_Icc (poissonSwitchBlockingStart n i) n n q
  let s := Real.sqrt (poissonSwitchBlockingLength n:ℝ)
  have hs : (n:ℝ)^4 ≤ s := by
    have hL := Real.sqrt_le_sqrt (pow_eight_le_cast_poissonSwitchBlockingLength n)
    rw [show (n:ℝ)^8 = ((n:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)] at hL
    exact hL
  have hsp : 0 < s := (pow_pos hNP _).trans_le hs
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hsp.le) h.1
  · have hB : clippedPoissonSwitchBlock (poissonSwitchBlockingStart n i) n n q ≤ (n:ℝ)^3 := by
      have h' := h.2
      rw [Fintype.card_fin,Nat.cast_pow] at h'
      calc
        _ ≤ (n:ℝ)^2*(n:ℝ) := h'
        _ = _ := by ring
    change s⁻¹ * clippedPoissonSwitchBlock (poissonSwitchBlockingStart n i) n n q ≤ _
    calc
      _ ≤ s⁻¹*(n:ℝ)^3 := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hsp.le)
      _ ≤ ((n:ℝ)^4)⁻¹*(n:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hNP _) hs) (by positivity)
      _ = _ := by field_simp [hNP.ne']

def poissonSwitchBlockingScaledSum (n : ℕ) (q : PoissonSwitchBlockState n) : ℝ :=
  ∑ i, poissonSwitchBlockingScaledWindow n i (q i)

theorem measurable_poissonSwitchBlockingScaledSum (n : ℕ) :
    Measurable (poissonSwitchBlockingScaledSum n) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ (measurable_poissonSwitchBlockingScaledWindow n i).comp
    (measurable_pi_apply i))

set_option maxHeartbeats 4000000 in
theorem exists_poissonSwitchBlockingCouplings :
    ∃ P : ∀ n, Measure (State × PoissonSwitchBlockState n),
      (∀ n, (P n).map Prod.fst = law) ∧
      (∀ n, (P n).map Prod.snd = poissonSwitchBlockingMeasure n) ∧
      Tendsto (fun n ↦ Var[fun p ↦ poissonSwitchBlockingScaledSum n p.2 -
        poissonLineSwitchCountScaled (poissonSwitchBlockingLength n:ℝ) p.1;P n]) atTop (𝓝 0) := by
  obtain ⟨C,hC,D,hD,hApprox⟩ := exists_poissonSeparatedBlockApproximation
  have hExists (n : ℕ) := hApprox (n^6) (n^2) (2*n+4) n (R:=(n:ℝ)) (by positivity)
    (by push_cast; linarith)
  choose P hP hQ hVar using hExists
  refine ⟨P,hP,hQ,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n ↦ variance_nonneg _ _) _ 
    (tendsto_poissonSwitchBlockingError_div_pow hC.le hD.le)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let r := (poissonSwitchBlockingLength n:ℝ)
  let Z (p : State × PoissonSwitchBlockState n) := poissonLineSwitchCountReal r p.1 -
    ∑ i, clippedPoissonSwitchBlock (poissonSwitchBlockingStart n i) n n (p.2 i)
  have hZ : Var[Z;P n] ≤ poissonSwitchBlockingError C D n := by
    have h := hVar n
    push_cast at h
    have he (i : Fin (n^6)) : poissonSwitchBlockingStart n i =
        fun j : Fin (n^2) ↦ (separatedUnitBlockIndex (2*n+4) i j:ℝ) := rfl
    simpa only [Z,r,cast_poissonSwitchBlockingLength,he,poissonSwitchBlockingError] using h
  have hEq : (fun p ↦ poissonSwitchBlockingScaledSum n p.2 -
      poissonLineSwitchCountScaled r p.1) = fun p ↦ (Real.sqrt r)⁻¹ * (-Z p) := by
    funext p
    simp only [poissonSwitchBlockingScaledSum,poissonSwitchBlockingScaledWindow,
      poissonLineSwitchCountScaled,Z,← Finset.mul_sum]
    ring
  rw [hEq,variance_const_mul,variance_fun_neg,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hErr : 0 ≤ poissonSwitchBlockingError C D n := (variance_nonneg _ _).trans hZ
  rw [mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hZ (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left hErr (pow_pos (by exact_mod_cast hn) _) (pow_eight_le_cast_poissonSwitchBlockingLength n))

end NHBandPoisson.PlanarPoissonSample
