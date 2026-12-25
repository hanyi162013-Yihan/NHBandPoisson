module

public import NHBandPoisson.RingIncrementPathCell
public import NHBandPoisson.UnitIntervalWeightedPathIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-! A periodic linear interpolant has exactly the same mean as
the uniform average over its block sites. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

/-- Integration of a continuous path against the uniform probability on the unit interval. -/
def unitIntervalPathMean := unitIntervalWeightedPathIntegralCLM (1 : C(unitInterval, ℝ))

theorem unitIntervalPathMean_eq_integral (f : C(unitInterval, ℝ)) :
    unitIntervalPathMean f = ∫ t, f (projIcc 0 1 zero_le_one t) ∂unitIntervalUniformReal := by
  simp [unitIntervalPathMean,unitIntervalPathProductIntegral]

theorem integral_quadraticRingPrefixWeight {ℓ : ℕ} (i : Fin ℓ) :
    (∫ t in (0:ℝ)..1, quadraticRingPrefixWeight ℓ t i) =
      ((ℓ:ℝ)-(i.val:ℝ)-1/2)/(ℓ:ℝ) := by
  let a : ℝ := ℓ
  let p : ℝ := (i.val:ℝ)/a
  let q : ℝ := ((i.val:ℝ)+1)/a
  let g (t : ℝ) := quadraticRingPrefixWeight ℓ t i
  have ha : 0 < a := Nat.cast_pos.mpr i.pos
  have hp : 0 ≤ p := by unfold p; positivity
  have hpq : p ≤ q := by
    unfold p q
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le
  have hq : q ≤ 1 := (div_le_one ha).mpr (by unfold a; exact_mod_cast i.isLt)
  have hI (s t : ℝ) : IntervalIntegrable g volume s t :=
    (continuous_quadraticRingPrefixWeight ℓ i).intervalIntegrable _ _
  have hP : (∫ t in (0:ℝ)..p, g t) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ ↦ 0) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le hp] at ht
    have h := (le_div_iff₀ ha).mp ht.2
    change min 1 (max 0 (a*t-(i.val:ℝ))) = 0
    rw [max_eq_left (sub_nonpos.mpr (by rwa [mul_comm])),min_eq_right zero_le_one]
  have hQ : (∫ t in p..q, g t) = (1/2)/a := by
    have hEq := intervalIntegral.integral_congr (μ:=volume) (a:=p) (b:=q)
      (f:=g) (g:=fun t ↦ a*t-(i.val:ℝ)) ?_
    · have hLin : IntervalIntegrable (fun t : ℝ ↦ a*t) volume p q :=
        (continuous_id.const_mul a).intervalIntegrable _ _
      rw [hEq,intervalIntegral.integral_sub hLin intervalIntegrable_const,
        intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
      unfold p q
      simp only [smul_eq_mul]
      field_simp [ha.ne']
      ring
    · intro t ht
      rw [uIcc_of_le hpq] at ht
      have hlo := (div_le_iff₀ ha).mp ht.1
      have hhi := (le_div_iff₀ ha).mp ht.2
      change min 1 (max 0 (a*t-(i.val:ℝ))) = a*t-(i.val:ℝ)
      rw [max_eq_right (by linarith only [hlo,mul_comm a t]),
        min_eq_right (by linarith only [hhi,mul_comm a t])]
  have hT : (∫ t in q..(1:ℝ), g t) = 1-q := by
    refine (intervalIntegral.integral_congr (g:=fun _ ↦ 1) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le hq] at ht
    have hlo := (div_le_iff₀ ha).mp ht.1
    have h : 1 ≤ a*t-(i.val:ℝ) := by linarith only [hlo,mul_comm a t]
    change min 1 (max 0 (a*t-(i.val:ℝ))) = 1
    rw [max_eq_right (zero_le_one.trans h),min_eq_left h]
  change (∫ t in (0:ℝ)..1, g t) = (a-(i.val:ℝ)-1/2)/a
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 q) (hI q 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 p) (hI p q),hP,hQ,hT]
  unfold q
  field_simp [ha.ne']
  ring

theorem sum_quadraticRingPrefixWeight_sites {ℓ : ℕ} (i : Fin ℓ) :
    (∑ j : Fin ℓ, quadraticRingPrefixWeight ℓ (quadraticRingSiteTime j) i) =
      (ℓ:ℝ)-(i.val:ℝ)-1 := by
  have hPoint (j : Fin ℓ) :
      quadraticRingPrefixWeight ℓ (quadraticRingSiteTime j) i = if i < j then 1 else 0 := by
    have h := congrFun (quadraticRingCenteredPrefixWeight_at_site j) i
    simp only [quadraticRingCenteredPrefixWeight,centeredIndicatorDirection_apply,card_prefixBonds] at h
    change quadraticRingPrefixWeight ℓ ((j.val:ℝ)/(ℓ:ℝ)) i =
      if i < j then 1 else 0
    have hSet : i < j ↔ i ∈ prefixBonds j := by
      change i.val < j.val ↔ i ∈ prefixBonds j
      simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [hSet]
    linarith only [h]
  simp_rw [hPoint]
  rw [← Finset.sum_filter]
  have hSet : Finset.univ.filter (fun j : Fin ℓ ↦ i < j) = Finset.Ioi i := by ext j; simp
  rw [hSet,Finset.sum_const,nsmul_eq_mul,mul_one,Fin.card_Ioi]
  have hℓ : i.val+1 ≤ ℓ := i.isLt
  rw [show ℓ-1-i.val = ℓ-(i.val+1) by omega,Nat.cast_sub hℓ,Nat.cast_add,Nat.cast_one]
  ring

set_option maxHeartbeats 5700000 in
theorem unitIntervalPathMean_ringIncrementPathReadout {ℓ : ℕ} (hℓ : 0 < ℓ)
    (c : ℝ) (y : RingIncrements ℓ) :
    unitIntervalPathMean (ringIncrementPathReadout ℓ c y) =
      (∑ j : Fin ℓ, ringIncrementPathReadout ℓ c y (quadraticRingSiteTime j))/(ℓ:ℝ) := by
  let f := ringIncrementPathReadout ℓ c y
  let G (i : Fin ℓ) (t : ℝ) := y.val i*quadraticRingPrefixWeight ℓ t i
  have hG (i : Fin ℓ) : Continuous (G i) := (continuous_quadraticRingPrefixWeight ℓ i).const_mul _
  have hGi (i : Fin ℓ) : IntervalIntegrable (G i) volume 0 1 := (hG i).intervalIntegrable _ _
  rw [unitIntervalPathMean_eq_integral]
  change (∫ t in Icc (0:ℝ) 1, f (projIcc 0 1 zero_le_one t)) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have hEq (t : ℝ) (ht : t ∈ Icc 0 1) :
      f (projIcc 0 1 zero_le_one t) = c*∑ i, G i t := by
    rw [projIcc_of_mem _ ht]
    exact ringIncrementPathReadout_apply c y ⟨t,ht⟩
  have hInt : (∫ t in (0:ℝ)..1, f (projIcc 0 1 zero_le_one t)) =
      ∫ t in (0:ℝ)..1, c*∑ i, G i t :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le zero_le_one])
  rw [hInt,intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _ ↦ hGi i)]
  simp only [G,intervalIntegral.integral_const_mul,integral_quadraticRingPrefixWeight,
    ringIncrementPathReadout_apply,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sum_quadraticRingPrefixWeight_sites]
  have hPos : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr hℓ
  apply (eq_div_iff hPos.ne').mpr
  rw [mul_assoc,Finset.sum_mul]
  have he (i : Fin ℓ) : y.val i*(((ℓ:ℝ)-(i.val:ℝ)-1/2)/(ℓ:ℝ))*(ℓ:ℝ) =
      y.val i*((ℓ:ℝ)-(i.val:ℝ)-1)+(1/2)*y.val i := by
    field_simp [hPos.ne']
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [y.property,mul_zero,add_zero]

end NHBandPoisson
