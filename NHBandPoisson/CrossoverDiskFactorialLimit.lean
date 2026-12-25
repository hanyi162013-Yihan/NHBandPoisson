module

public import NHBandPoisson.CrossoverDiskCountCalibration
public import Mathlib.Order.Filter.Curry

/-! A vanishing normalized count variance and bounded count moments
give the large-disk falling-factorial limit at every fixed rank. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 2200000 in
theorem tendsto_crossover_diskFactorialRatio
    {ι Ω : Type*} [MeasurableSpace Ω] {L : Filter ι}
    (μ : ι→Measure Ω) [∀ i,IsProbabilityMeasure (μ i)]
    (N : ι→Ω→ℕ) (s : ι→ℝ) (hN : ∀ i,Measurable (N i))
    (hs : Tendsto s L atTop)
    (hInt : ∀ i j,Integrable (fun x ↦ (N i x:ℝ)^j) (μ i))
    (hBound : ∀ j : ℕ,∃ C≥(0:ℝ),∀ᶠ i in L,
      (∫ x,((N i x:ℝ)/s i)^j ∂μ i)≤C)
    (hVar : Tendsto (fun i ↦ ∫ x,((N i x:ℝ)/s i-1)^2 ∂μ i) L (𝓝 0)) (m : ℕ) :
    Tendsto (fun i ↦ ∫ x,((N i x).descFactorial m:ℝ)/(s i)^m ∂μ i) L (𝓝 1) := by
  classical
  let Y (i : ι) (x : Ω) := (N i x:ℝ)/s i
  let M (j : ℕ) (i : ι) := ∫ x,(Y i x)^j ∂μ i
  let F (i : ι) := ∫ x,((N i x).descFactorial m:ℝ)/(s i)^m ∂μ i
  have hs₁ : ∀ᶠ i in L,1≤s i := hs.eventually (eventually_ge_atTop _)
  have hPow (i : ι) (j : ℕ) : Integrable (fun x ↦ (Y i x)^j) (μ i) := by
    simpa only [Y,div_pow] using (hInt i j).div_const ((s i)^j)
  have hFactorial (i : ι) : Integrable (fun x ↦ ((N i x).descFactorial m:ℝ)/(s i)^m) (μ i) := by
    apply Integrable.div_const
    apply (hInt i m).mono'
    · exact ((measurable_of_countable (fun n : ℕ ↦ (n.descFactorial m:ℝ))).comp (hN i)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.descFactorial_le_pow (N i x) m
  have hV (i : ι) : Integrable (fun x ↦ (Y i x-1)^2) (μ i) := by
    refine (((hPow i 2).sub ((hPow i 1).const_mul 2)).add (integrable_const (1:ℝ))).congr ?_
    apply ae_of_all
    intro x
    change (Y i x)^2-2*(Y i x)^1+1=(Y i x-1)^2
    ring
  choose C hC hMC using hBound
  have hMLim : Tendsto (M m) L (𝓝 1) := by
    refine tendsto_crossover_countMoment_of_bound m (hC (2*(m-1))) (hMC (2*(m-1))) hVar ?_
    intro ε hε
    filter_upwards [hs₁] with i hi
    exact crossover_abs_integral_countPow_sub_one_le m hε
      (ae_of_all _ (fun x ↦ div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hi)))
      (hPow i m) (hPow i (2*(m-1))) (hV i)
  let c (j : ℕ) := (Nat.stirlingSecond m j:ℝ)
  let K := ∑ j ∈ Finset.range m,c j*C j
  have hDiff : ∀ᶠ i in L,0≤M m i-F i ∧ M m i-F i≤K/(s i) := by
    have hAll : ∀ᶠ i in L,∀ j∈Finset.range m,M j i≤C j :=
      (eventually_all_finset _).mpr (fun j _ ↦ hMC j)
    filter_upwards [hs₁,hAll] with i hi hUpper
    have hs0 : 0<s i := zero_lt_one.trans_le hi
    have hPoint (x : Ω) :
        ((N i x).descFactorial m:ℝ)/(s i)^m≤(Y i x)^m := by
      change _≤((N i x:ℝ)/s i)^m
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow (N i x) m)
        (pow_nonneg hs0.le _)
    refine ⟨sub_nonneg.mpr (integral_mono (hFactorial i) (hPow i m) hPoint),?_⟩
    have hPt (x : Ω) : (Y i x)^m-((N i x).descFactorial m:ℝ)/(s i)^m≤
        (∑ j ∈ Finset.range m,c j*(Y i x)^j)/(s i) :=
      crossover_scaled_countPow_sub_descFactorial_le (N i x) m hi
    have hI : Integrable (fun x ↦ (∑ j ∈ Finset.range m,c j*(Y i x)^j)/(s i)) (μ i) :=
      (integrable_finsetSum _ (fun j _ ↦ (hPow i j).const_mul (c j))).div_const _
    have hIeq : (∫ x,(∑ j ∈ Finset.range m,c j*(Y i x)^j)/(s i) ∂μ i)=
        (∑ j ∈ Finset.range m,c j*M j i)/(s i) := by
      rw [integral_div,integral_finsetSum]
      · simp only [integral_const_mul,M]
      · exact fun j _ ↦ (hPow i j).const_mul (c j)
    have h := integral_mono ((hPow i m).sub (hFactorial i)) hI hPt
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hPow i m) (hFactorial i),hIeq] at h
    change M m i-F i≤_ at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hs0.le)
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hUpper j hj) (Nat.cast_nonneg _)
  have hK : Tendsto (fun i ↦ K/(s i)) L (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hs).const_mul K
  have hD : Tendsto (fun i ↦ M m i-F i) L (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
      (hDiff.mono fun _ h ↦ h.1) (hDiff.mono fun _ h ↦ h.2)
  have hF := hMLim.sub hD
  simpa only [sub_sub_cancel,sub_zero,F] using hF

set_option maxHeartbeats 1500000 in
/-- Matching normalized falling-factorial limits force the comparison
multiplier to be one, with the matrix-size limit taken at each fixed radius. -/
theorem crossover_rankMultiplier_eq_one_of_factorialLimits
    (F : ℝ→ℕ→ℝ) (G : ℝ→ℝ) (θ : ℝ)
    (hF : Tendsto (fun x : ℝ×ℕ ↦ F x.1 x.2) ((atTop : Filter ℝ).curry (atTop : Filter ℕ)) (𝓝 1))
    (hG : Tendsto G atTop (𝓝 1))
    (hPointwise : ∀ᶠ s in atTop,Tendsto (F s) (atTop : Filter ℕ) (𝓝 (θ*G s))) : θ=1 := by
  have hLimit : Tendsto (fun s ↦ θ*G s) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h' := Metric.tendsto_nhds.mp hF (ε/2) (half_pos hε)
    have hSmall : ∀ᶠ s : ℝ in atTop,∀ᶠ n : ℕ in atTop,dist (F s n) 1<ε/2 :=
      eventually_curry_iff.mp h'
    filter_upwards [hSmall,hPointwise] with s hs hF'
    have hDist : Tendsto (fun n ↦ dist (F s n) (1:ℝ)) atTop (𝓝 (dist (θ*G s) 1)) :=
      hF'.dist tendsto_const_nhds
    exact (le_of_tendsto hDist (hs.mono fun n hn ↦ hn.le)).trans_lt (half_lt_self hε)
  simpa only [mul_one] using tendsto_nhds_unique (hG.const_mul θ) hLimit

end NHBandPoisson
