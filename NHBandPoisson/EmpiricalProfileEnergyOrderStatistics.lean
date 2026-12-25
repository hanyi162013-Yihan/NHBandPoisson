module

public import NHBandPoisson.EmpiricalQuantileOrderStatistic
public import NHBandPoisson.UnitIntervalProfileEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The integrated squared empirical error equals its classical
finite sum over the normalized ordered observations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

private theorem integral_sq_sub_time (x a b : ℝ) :
    (∫ t in a..b, (x-t)^2) = (b-a)*((x-(a+b)/2)^2+(b-a)^2/12) := by
  calc
    _ = ∫ t in a..b, (t-x)^2 := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = ∫ t in a-x..b-x, t^2 :=
      intervalIntegral.integral_comp_sub_right (f:=fun t : ℝ ↦ t^2) x
    _ = _ := by rw [integral_pow]; ring

set_option maxHeartbeats 16000000 in
theorem unitIntervalProfileEnergy_eq_orderStatistics_sum
    {r : ℝ} (hr : 0 < r) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Icc 0 r)
    (hN : 0 < S.card) (F : unitInterval → unitInterval) (hF : Monotone F)
    (hCount : ∀ t : unitInterval, (F t:ℝ) =
      ((S.filter (fun x ↦ x < (t:ℝ)*r)).card:ℝ)/(S.card:ℝ)) :
    unitIntervalProfileEnergy (Real.sqrt (S.card:ℝ)) F =
      (∑ i : Fin S.card, (S.orderEmbOfFin rfl i/r-((i.val:ℝ)+1/2)/(S.card:ℝ))^2)+1/(12*(S.card:ℝ)) := by
  let N := (S.card:ℝ)
  have hN' : 0 < N := by
    change 0 < (S.card:ℝ)
    exact_mod_cast hN
  let a (k : ℕ) := (k:ℝ)/N
  let Q := unitIntervalGeneralizedInverse F
  let g (t : ℝ) := (Real.sqrt N*unitIntervalProfileDiscrepancy Q t)^2
  have hG : Measurable g := ((measurable_unitIntervalProfileDiscrepancy
    (monotone_unitIntervalGeneralizedInverse F)).const_mul (Real.sqrt N)).pow_const _
  have ha : Monotone a := fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast h) hN'.le
  have ha₀ : a 0 = 0 := by simp [a]
  have ha₁ : a S.card = 1 := div_self hN'.ne'
  have hProj {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      projIcc 0 1 zero_le_one t = (⟨t,ht⟩ : unitInterval) := by
    apply Subtype.ext
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hI : Integrable g unitIntervalUniformReal := by
    refine ⟨hG.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=N) ?_⟩
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))] with t ht
    let u : unitInterval := ⟨t,ht⟩
    change ‖(Real.sqrt N*((Q (projIcc 0 1 zero_le_one t):ℝ)-t))^2‖ ≤ N
    rw [hProj ht,Real.norm_of_nonneg (sq_nonneg _),mul_pow,Real.sq_sqrt hN'.le]
    have hD : |(Q u:ℝ)-t| ≤ 1 := abs_le.mpr ⟨by linarith [(Q u).2.1,ht.2],
      by linarith [(Q u).2.2,ht.1]⟩
    have hS := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rw [sq_abs,one_pow] at hS
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hS hN'.le
  have hA (k : ℕ) (hk : k < S.card) : IntervalIntegrable g volume (a k) (a (k+1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.le_succ k))).mpr
    have hSub : Ioc (a k) (a (k+1)) ⊆ Icc (0:ℝ) 1 := by
      intro t ht
      exact ⟨(show 0 ≤ a k by rw [← ha₀]; exact ha (Nat.zero_le k)).trans ht.1.le,
        ht.2.trans (by rw [← ha₁]; exact ha (Nat.succ_le_of_lt hk))⟩
    exact (show IntegrableOn g (Icc (0:ℝ) 1) volume from hI).mono_set hSub
  have hSum :
      (∫ t, g t ∂unitIntervalUniformReal) =
        ∑ i : Fin S.card, ∫ t in a i.val..a (i.val+1), g t := by
    rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
    have h := (intervalIntegral.sum_integral_adjacent_intervals hA).symm
    rw [ha₀,ha₁] at h
    rw [h,Fin.sum_univ_eq_sum_range (fun i ↦ ∫ t in a i..a (i+1), g t)]
  have hCell (i : Fin S.card) :
      (∫ t in a i.val..a (i.val+1), g t) =
        (S.orderEmbOfFin rfl i/r-((i.val:ℝ)+1/2)/N)^2+1/(12*N^2) := by
    let x := S.orderEmbOfFin rfl i/r
    have hLe : a i.val ≤ a (i.val+1) := ha (Nat.le_succ _)
    have he : (∫ t in a i.val..a (i.val+1), g t) =
        ∫ t in a i.val..a (i.val+1), N*(x-t)^2 := by
      simp only [intervalIntegral.integral_of_le hLe]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have htI : t ∈ Icc (0:ℝ) 1 :=
        ⟨(show 0 ≤ a i.val by rw [← ha₀]; exact ha (Nat.zero_le _)).trans ht.1.le,
          ht.2.trans (by rw [← ha₁]; exact ha (Nat.succ_le_of_lt i.isLt))⟩
      let u : unitInterval := ⟨t,htI⟩
      have hLo : (i.val:ℝ)/N < (u:ℝ) := ht.1
      have hHi : (u:ℝ) ≤ ((i.val:ℝ)+1)/N := by simpa only [a,Nat.cast_add,Nat.cast_one] using ht.2
      have hQ : (Q u:ℝ) = x := coe_unitIntervalGeneralizedInverse_eq_orderEmbOfFin hr S hS F hF hCount i u hLo hHi
      change (Real.sqrt N*((Q (projIcc 0 1 zero_le_one t):ℝ)-t))^2 = _
      rw [hProj htI,hQ,mul_pow,Real.sq_sqrt hN'.le]
    rw [he,intervalIntegral.integral_const_mul,integral_sq_sub_time]
    simp only [a,Nat.cast_add,Nat.cast_one]
    change _ = (x-((i.val:ℝ)+1/2)/N)^2+1/(12*N^2)
    field_simp [hN'.ne']
    ring
  rw [unitIntervalProfileEnergy_eq_inverse _ hF]
  change (∫ t, g t ∂unitIntervalUniformReal) = _
  rw [hSum]
  simp only [hCell,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _+N*(1/(12*N^2)) = _+1/(12*N)
  congr 1
  field_simp [hN'.ne']

end NHBandPoisson
