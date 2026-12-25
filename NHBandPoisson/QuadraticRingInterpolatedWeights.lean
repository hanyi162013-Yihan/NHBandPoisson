module

public import NHBandPoisson.QuadraticRingPrefixCovariance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Clipped linear weights interpolate the prefixes on the ring.
Their centered differences have the square-sum bound needed for
Gaussian path tightness. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Topology

namespace NHBandPoisson

def quadraticRingPrefixWeight (ℓ : ℕ) (t : ℝ) (i : Fin ℓ) : ℝ :=
  min 1 (max 0 ((ℓ : ℝ)*t-(i.val : ℝ)))

theorem quadraticRingPrefixWeight_nonneg (ℓ : ℕ) (t : ℝ) (i : Fin ℓ) :
    0 ≤ quadraticRingPrefixWeight ℓ t i := by
  unfold quadraticRingPrefixWeight
  exact le_min zero_le_one (le_max_left _ _)

theorem quadraticRingPrefixWeight_le_one (ℓ : ℕ) (t : ℝ) (i : Fin ℓ) :
    quadraticRingPrefixWeight ℓ t i ≤ 1 := min_le_left _ _

theorem monotone_quadraticRingPrefixWeight (ℓ : ℕ) (i : Fin ℓ) :
    Monotone (fun t ↦ quadraticRingPrefixWeight ℓ t i) := by
  intro s t h
  exact min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _))

theorem continuous_quadraticRingPrefixWeight (ℓ : ℕ) (i : Fin ℓ) :
    Continuous (fun t ↦ quadraticRingPrefixWeight ℓ t i) := by
  unfold quadraticRingPrefixWeight
  fun_prop

private theorem min_one_max_zero_eq (x : ℝ) :
    min 1 (max 0 x) = max 0 x-max 0 (x-1) := by
  rcases le_or_gt x 0 with h | h
  · have h' : x-1 ≤ 0 := by linarith
    rw [max_eq_left h,max_eq_left h',min_eq_right zero_le_one,sub_zero]
  · rw [max_eq_right h.le]
    rcases le_or_gt x 1 with h' | h'
    · rw [min_eq_right h',max_eq_left (sub_nonpos.mpr h'),sub_zero]
    · rw [min_eq_left h'.le,max_eq_right (sub_nonneg.mpr h'.le)]
      ring

theorem sum_quadraticRingPrefixWeight (ℓ : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∑ i, quadraticRingPrefixWeight ℓ t i) = (ℓ : ℝ)*t := by
  let x := (ℓ : ℝ)*t
  let f (n : ℕ) := max 0 (x-(n : ℝ))
  have h (i : Fin ℓ) : quadraticRingPrefixWeight ℓ t i = f i.val-f (i.val+1) := by
    unfold quadraticRingPrefixWeight f x
    rw [min_one_max_zero_eq,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i-f (i+1)) ℓ]
  have hTel (n : ℕ) : (∑ i ∈ Finset.range n, (f i-f (i+1))) = f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [hTel]
  unfold f x
  rw [Nat.cast_zero,sub_zero,max_eq_right (mul_nonneg (Nat.cast_nonneg _) ht.1),
    max_eq_left (sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)).trans_eq (mul_one _))),sub_zero]

def quadraticRingCenteredPrefixWeight (ℓ : ℕ) (t : ℝ) (i : Fin ℓ) : ℝ :=
  quadraticRingPrefixWeight ℓ t i-t

theorem sum_quadraticRingCenteredPrefixWeight (ℓ : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∑ i, quadraticRingCenteredPrefixWeight ℓ t i) = 0 := by
  simp only [quadraticRingCenteredPrefixWeight,Finset.sum_sub_distrib,sum_quadraticRingPrefixWeight ℓ ht,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self]

theorem quadraticRingCenteredPrefixWeight_at_site {ℓ : ℕ} (j : Fin ℓ) :
    quadraticRingCenteredPrefixWeight ℓ ((j.val : ℝ)/(ℓ : ℝ)) =
      (centeredIndicatorDirection (prefixBonds j)).val := by
  funext i
  have hℓ : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr j.pos
  rw [quadraticRingCenteredPrefixWeight,centeredIndicatorDirection_apply,card_prefixBonds]
  congr 1
  unfold quadraticRingPrefixWeight
  rw [mul_div_cancel₀ _ hℓ.ne']
  have hSet : i ∈ prefixBonds j ↔ i.val < j.val := by
    simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : i.val < j.val
  · have h₁ : 1 ≤ (j.val : ℝ)-(i.val : ℝ) := by
      have hₙ : i.val+1 ≤ j.val := h
      have hᵣ : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hₙ
      linarith
    rw [ite_eq_left (hSet.mpr h),max_eq_right (zero_le_one.trans h₁),min_eq_left h₁]
  · have h' : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast le_of_not_gt h
    rw [ite_eq_right (fun hs ↦ h (hSet.mp hs)),max_eq_left (sub_nonpos.mpr h'),min_eq_right zero_le_one]

set_option maxHeartbeats 4700000 in
theorem sum_sq_sub_quadraticRingCenteredPrefixWeight_le (ℓ : ℕ)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (∑ i, (quadraticRingCenteredPrefixWeight ℓ t i-quadraticRingCenteredPrefixWeight ℓ s i)^2) ≤
      (ℓ : ℝ)*|t-s| := by
  wlog h : s ≤ t generalizing s t
  · have h' := this ht hs (le_of_not_ge h)
    simpa only [abs_sub_comm t s,show ∀ a b : ℝ, (a-b)^2 = (b-a)^2 by intros; ring] using h'
  let d (i : Fin ℓ) := quadraticRingPrefixWeight ℓ t i-quadraticRingPrefixWeight ℓ s i
  let D := t-s
  have hD : 0 ≤ D := sub_nonneg.mpr h
  have hd (i : Fin ℓ) : 0 ≤ d i := sub_nonneg.mpr (monotone_quadraticRingPrefixWeight ℓ i h)
  have hd₁ (i : Fin ℓ) : d i ≤ 1 :=
    (sub_le_self _ (quadraticRingPrefixWeight_nonneg ℓ s i)).trans
      (quadraticRingPrefixWeight_le_one ℓ t i)
  have hSum : (∑ i, d i) = (ℓ : ℝ)*D := by
    unfold d D
    rw [Finset.sum_sub_distrib,sum_quadraticRingPrefixWeight ℓ ht,sum_quadraticRingPrefixWeight ℓ hs]
    ring
  have hSq : (∑ i, d i^2) ≤ (ℓ : ℝ)*D := by
    rw [← hSum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr (hd₁ i))]
  have hEq (i : Fin ℓ) :
      (quadraticRingCenteredPrefixWeight ℓ t i-quadraticRingCenteredPrefixWeight ℓ s i)^2 =
      d i^2-(2*D)*d i+D^2 := by unfold quadraticRingCenteredPrefixWeight d D; ring
  simp_rw [hEq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hSum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  change (∑ i, d i^2)-(2*D)*((ℓ : ℝ)*D)+(ℓ : ℝ)*D^2 ≤ (ℓ : ℝ)*D
  nlinarith only [hSq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ) (sq_nonneg D)]

end NHBandPoisson
