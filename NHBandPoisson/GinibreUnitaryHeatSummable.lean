module

public import NHBandPoisson.GinibreUnitaryWeylModes
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Gaussian decay dominates the polynomial growth of the squared
Weyl dimension. This supplies a summable majorant on the full group. -/

@[expose] public noncomputable section

open scoped BigOperators
open Filter

namespace NHBandPoisson

theorem summable_ginibreShiftedGaussian_mul_pow (p : ℕ) (c t : ℝ) (ht : 0<t) :
    Summable fun z : ℤ ↦ (1+|(z:ℝ)|)^p * Real.exp (-t*((z:ℝ)-c)^2/2) := by
  let r := t/2
  have hr : 0<r := by dsimp [r]; positivity
  have hnat : Summable fun n : ℕ ↦ (1+(n:ℝ))^p * Real.exp (-r*(n:ℝ)) := by
    have h := (summable_nat_add_iff (f:=fun n : ℕ ↦ (n:ℝ)^p*Real.exp (-r*(n:ℝ))) 1).mpr
      (Real.summable_pow_mul_exp_neg_nat_mul p hr)
    refine (h.mul_left (Real.exp r)).congr fun n ↦ ?_
    push_cast
    rw [show -r*((n:ℝ)+1) = -r*(n:ℝ) + -r by ring, Real.exp_add, add_comm 1 (n:ℝ)]
    calc
      _ = (1+(n:ℝ))^p * Real.exp (-r*(n:ℝ)) * (Real.exp r * Real.exp (-r)) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, add_comm 1 (n:ℝ)]
  have hbound (x : ℝ) : (1+|x|)^p * Real.exp (-t*(x-c)^2/2) ≤
      Real.exp (r*(c^2+1/2)) * ((1+|x|)^p * Real.exp (-r*|x|)) := by
    have hquad : |x| ≤ (x-c)^2 + c^2 + 1/2 := by
      nlinarith [sq_nonneg (x-2*c), sq_nonneg (|x|-1), sq_abs x]
    have hExp : -t*(x-c)^2/2 ≤ r*(c^2+1/2) + -r*|x| := by
      dsimp [r]
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hquad)]
    rw [← mul_assoc, mul_comm (Real.exp (r*(c^2+1/2))) _, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone hExp) (by positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (hnat.mul_left (Real.exp (r*(c^2+1/2)))).of_nonneg_of_le (fun _ ↦ by positivity) ?_
    intro n
    simpa only [Int.cast_natCast, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)] using hbound (n:ℝ)
  · refine (hnat.mul_left (Real.exp (r*(c^2+1/2)))).of_nonneg_of_le (fun _ ↦ by positivity) ?_
    intro n
    simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)] using
      hbound (-(n:ℝ))

theorem summable_ginibreProductOnFin {A : Type*} {f : A → ℝ} (hf : Summable f)
    (h0 : ∀ a, 0≤f a) (k : ℕ) :
    Summable fun a : Fin k → A ↦ ∏ i : Fin k, f (a i) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) ↦ A)
    apply e.summable_iff.mp
    have hp := hf.mul_of_nonneg ih h0 (fun _ ↦ Finset.prod_nonneg (fun i _ ↦ h0 _))
    refine hp.congr fun a ↦ ?_
    simp [e, Fin.prod_univ_succ]

variable {k : ℕ}
local notation "F" => Fin k

def ginibreWeylFrequencyCenter (k : ℕ) : ℝ := ((k:ℝ)-1)/2

def ginibreWeylZeroEnergy (k : ℕ) : ℝ :=
  ∑ i : Fin k, ((i.val:ℝ)-ginibreWeylFrequencyCenter k)^2

def ginibreWeylModeEnergy (a : GinibreWeylMode k) : ℝ :=
  ((∑ i : F, ((a.val i:ℝ)-ginibreWeylFrequencyCenter k)^2) - ginibreWeylZeroEnergy k)/2

theorem ginibreWeylModeDimension_le_product (a : GinibreWeylMode k) :
    ginibreWeylModeDimension a ≤ ∏ i : F, (1+|(a.val i:ℝ)|)^(2*k*k) := by
  let f (i : F) := 1 + |(a.val i:ℝ)|
  let P := ∏ i : F, f i
  have hf (i : F) : 1≤f i := le_add_of_nonneg_right (abs_nonneg _)
  have hP : 1≤P := Finset.one_le_prod₀ (fun i _ ↦ hf i)
  have hfP (i : F) : f i≤P := by
    have h := Finset.prod_mono_of_subset_of_one_le₀
      (f:=f) (g:=f) (Finset.subset_univ ({i}:Finset F))
      (fun j _ ↦ (zero_le_one.trans (hf j))) (fun _ _ ↦ le_rfl) (fun j _ _ ↦ hf j)
    simpa [P] using h
  have hbound (i j : F) : (a.val j:ℝ)-(a.val i:ℝ) ≤ P^2 := by
    calc
      _ ≤ |(a.val j:ℝ)-(a.val i:ℝ)| := le_abs_self _
      _ ≤ |(a.val j:ℝ)|+|(a.val i:ℝ)| := abs_sub _ _
      _ ≤ f i*f j := by
        have h : 0 ≤ |(a.val i:ℝ)| * |(a.val j:ℝ)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        dsimp [f]
        nlinarith
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul (hfP i) (hfP j) (by linarith [hf j]) (by linarith)
  have hpos (i j : F) (h : j∈Finset.Ioi i) :
      0≤(a.val j:ℝ)-(a.val i:ℝ) := by
    have := a.property (Finset.mem_Ioi.mp h)
    exact sub_nonneg.mpr (by exact_mod_cast this.le)
  have hrow (i : F) : (∏ j ∈ Finset.Ioi i, ((a.val j:ℝ)-(a.val i:ℝ))) ≤ P^(2*k) := by
    calc
      _ ≤ ∏ _ ∈ Finset.Ioi i, P^2 :=
        Finset.prod_le_prod₀ (hpos i) (fun j _ ↦ hbound i j)
      _ = P^(2*(Finset.Ioi i).card) := by rw [Finset.prod_const, pow_mul]
      _ ≤ _ := by
        apply pow_le_pow_right₀ hP
        apply Nat.mul_le_mul_left
        simpa using Finset.card_le_univ (Finset.Ioi i)
  have hV : (∏ i : F, ∏ j ∈ Finset.Ioi i, ((a.val j:ℝ)-(a.val i:ℝ))) ≤ P^(2*k*k) := by
    calc
      _ ≤ ∏ _ : F, P^(2*k) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg (hpos i)) (fun i _ ↦ hrow i)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hD : 1≤∏ i : F, (i.val.factorial : ℝ) :=
    Finset.one_le_prod₀ (fun i _ ↦ by exact_mod_cast Nat.factorial_pos i.val)
  rw [Finset.prod_pow]
  unfold ginibreWeylModeDimension
  exact (div_le_self (Finset.prod_nonneg (fun i _ ↦ Finset.prod_nonneg (hpos i))) hD).trans hV

theorem summable_ginibreWeylModeDimension_sq_mul_heat (k : ℕ) (t : ℝ) (ht : 0<t) :
    Summable fun a : GinibreWeylMode k ↦
      ginibreWeylModeDimension a ^ 2 * Real.exp (-t*ginibreWeylModeEnergy a) := by
  let d := 2*k*k
  let c := ginibreWeylFrequencyCenter k
  let f (z : ℤ) := (1+|(z:ℝ)|)^(d*2) * Real.exp (-t*((z:ℝ)-c)^2/2)
  have hf : Summable f := summable_ginibreShiftedGaussian_mul_pow _ _ _ ht
  have hProd := summable_ginibreProductOnFin hf (fun z ↦ by dsimp [f]; positivity) k
  have hMode := hProd.comp_injective
    (show Function.Injective (fun a : GinibreWeylMode k ↦ a.val) from Subtype.val_injective)
  have hBound (a : GinibreWeylMode k) : ginibreWeylModeDimension a ^ 2 *
      Real.exp (-t*ginibreWeylModeEnergy a) ≤
      Real.exp (t*ginibreWeylZeroEnergy k/2) * (∏ i : Fin k, f (a.val i)) := by
    let q (i : Fin k) : ℝ := ((a.val i:ℝ)-c)^2
    have hExp : Real.exp (-t*ginibreWeylModeEnergy a) =
        Real.exp (t*ginibreWeylZeroEnergy k/2) *
          (∏ i : Fin k, Real.exp (-t*q i/2)) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      change -t*(((∑ i : Fin k, q i)-ginibreWeylZeroEnergy k)/2) =
        t*ginibreWeylZeroEnergy k/2 + (∑ i : Fin k, -t*q i/2)
      rw [← Finset.sum_div, ← Finset.mul_sum]
      ring
    rw [hExp]
    have hSq : ginibreWeylModeDimension a ^ 2 ≤
        ∏ i : Fin k, (1+|(a.val i:ℝ)|)^(d*2) := by
      calc
        _ ≤ (∏ i : Fin k, (1+|(a.val i:ℝ)|)^d)^2 :=
          pow_le_pow_left₀ (ginibreWeylModeDimension_pos a).le
            (ginibreWeylModeDimension_le_product a) _
        _ = _ := by rw [← Finset.prod_pow]; simp only [pow_mul]
    change _ ≤ Real.exp (t*ginibreWeylZeroEnergy k/2) * (∏ i : Fin k, f (a.val i))
    simp only [f, Finset.prod_mul_distrib]
    let e := ∏ i : Fin k, Real.exp (-t*q i/2)
    let C := Real.exp (t*ginibreWeylZeroEnergy k/2)
    change ginibreWeylModeDimension a ^ 2 * (C*e) ≤
      C*((∏ i : Fin k, (1+|(a.val i:ℝ)|)^(d*2))*e)
    rw [mul_left_comm (ginibreWeylModeDimension a ^ 2) C]
    have he : 0≤e := Finset.prod_nonneg (fun _ _ ↦ Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSq he) (Real.exp_nonneg _)
  exact (hMode.mul_left (Real.exp (t*ginibreWeylZeroEnergy k/2))).of_nonneg_of_le
    (fun _ ↦ by positivity) hBound

end NHBandPoisson
