module

public import NHBandPoisson.CriticalRingMassPathLaw
public import NHBandPoisson.NormalizedMassJointMomentReadout

/-! A change in a bounded number of increments changes the logarithm
of each normalized mass by at most twice its total absolute size. -/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators

namespace NHBandPoisson

theorem abs_scaled_ringIncrementPathReadout_sub_le {L : ℕ} (hL : 0 < L) {W : ℝ}
    (hW : 0 < W) (x y : RingIncrements L) (t : unitInterval) :
    let a := Real.sqrt ((L:ℝ)/W)
    let c := Real.sqrt (W/(L:ℝ))
    |a*ringIncrementPathReadout L c x t-a*ringIncrementPathReadout L c y t| ≤
      ∑ i, |x.val i-y.val i| := by
  intro a c
  let b := quadraticRingCenteredPrefixWeight L (t:ℝ)
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have he : a*c = 1 := by
    unfold a c
    rw [← Real.sqrt_mul (div_nonneg hL₀.le hW.le)]
    have h : ((L:ℝ)/W)*(W/(L:ℝ)) = 1 := by field_simp [hL₀.ne',hW.ne']
    rw [h,Real.sqrt_one]
  have hB (i : Fin L) : |b i| ≤ 1 := by
    have hp := quadraticRingPrefixWeight_nonneg L (t:ℝ) i
    have hq := quadraticRingPrefixWeight_le_one L (t:ℝ) i
    change |quadraticRingPrefixWeight L (t:ℝ) i-(t:ℝ)| ≤ 1
    exact abs_le.mpr ⟨by linarith only [hp,t.2.2],by linarith only [hq,t.2.1]⟩
  unfold ringIncrementPathReadout
  rw [quadraticRingInterpolatedPath_apply,quadraticRingInterpolatedPath_apply]
  change |a*(c*(∑ i, x.val i*b i))-a*(c*(∑ i, y.val i*b i))| ≤ _
  rw [← mul_assoc,← mul_assoc,he,one_mul,one_mul,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |x.val i*b i-y.val i*b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp_rw [← sub_mul,abs_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _) (hB i)

theorem ringScaledBlockMassReadout_le_exp_absIncrementDist {L : ℕ} (hL : 0 < L)
    {W : ℝ} (hW : 0 < W) (x y : RingIncrements L) (t : unitInterval) :
    ringScaledBlockMassReadout L W x t ≤
      Real.exp (2*(∑ i, |x.val i-y.val i|))*ringScaledBlockMassReadout L W y t := by
  let a := Real.sqrt ((L:ℝ)/W)
  let c := Real.sqrt (W/(L:ℝ))
  let T := ringIncrementPathReadout L c
  let D := ∑ i, |x.val i-y.val i|
  let E := exponentialPath a
  let A := ringPathSiteMean L
  have hAbs (s : unitInterval) : |a*T x s-a*T y s| ≤ D :=
    abs_scaled_ringIncrementPathReadout_sub_le hL hW x y s
  have hUpper (s : unitInterval) : E (T x) s ≤ Real.exp D*E (T y) s := by
    change Real.exp (a*T x s) ≤ Real.exp D*Real.exp (a*T y s)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have h := (abs_le.mp (hAbs s)).2; linarith only [h])
  have hLower (s : unitInterval) : E (T y) s ≤ Real.exp D*E (T x) s := by
    change Real.exp (a*T y s) ≤ Real.exp D*Real.exp (a*T x s)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have h := (abs_le.mp (hAbs s)).1; linarith only [h])
  have hA₁ : A (E (T y)) ≤ Real.exp D*A (E (T x)) := by
    have h := ringPathSiteMean_mono (ℓ := L) (f := E (T y))
      (g := Real.exp D • E (T x)) (fun s ↦ hLower s)
    rw [map_smul,smul_eq_mul] at h
    exact h
  have hAX : 0 < A (E (T x)) := ringPathSiteMean_exponentialPath_pos hL a (T x)
  have hAY : 0 < A (E (T y)) := ringPathSiteMean_exponentialPath_pos hL a (T y)
  have hInv : (A (E (T x)))⁻¹ ≤ Real.exp D*(A (E (T y)))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hAX hAY).mpr
    simpa only [one_mul,mul_comm] using hA₁
  have hProd := mul_le_mul hInv (hUpper t) (show 0 ≤ E (T x) t from Real.exp_nonneg _)
    (by positivity)
  change (A (E (T x)))⁻¹*E (T x) t ≤ Real.exp (2*D)*((A (E (T y)))⁻¹*E (T y) t)
  refine hProd.trans_eq ?_
  rw [two_mul,Real.exp_add]
  ring

theorem abs_min_sub_min_le_of_ratio {x y B b : ℝ}
    (hB : 0 ≤ B) (hb : 1 ≤ b) (hx : x ≤ b*y) (hy : y ≤ b*x) :
    |min x B-min y B| ≤ (b-1)*B := by
  have h (p q : ℝ) (hp : p ≤ b*q) : min p B ≤ b*min q B := by
    rcases le_or_gt q B with hq | hq
    · rw [min_eq_left hq]
      exact (min_le_left _ _).trans hp
    · rw [min_eq_right hq.le]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left hB hb)
  have hp := h x y hx
  have hq := h y x hy
  have hBx := mul_le_mul_of_nonneg_left (min_le_right x B) (sub_nonneg.mpr hb)
  have hBy := mul_le_mul_of_nonneg_left (min_le_right y B) (sub_nonneg.mpr hb)
  exact abs_le.mpr ⟨by nlinarith only [hq,hBx],by nlinarith only [hp,hBy]⟩

theorem abs_clipped_ringScaledBlockMassReadout_sub_le {L : ℕ} (hL : 0 < L)
    {W : ℝ} (hW : 0 < W) (x y : RingIncrements L) (t : unitInterval)
    {B : ℝ} (hB : 0 ≤ B) :
    |min (ringScaledBlockMassReadout L W x t) B-min (ringScaledBlockMassReadout L W y t) B| ≤
      (Real.exp (2*(∑ i, |x.val i-y.val i|))-1)*B := by
  apply abs_min_sub_min_le_of_ratio hB (Real.one_le_exp_iff.mpr (by positivity))
    (ringScaledBlockMassReadout_le_exp_absIncrementDist hL hW x y t)
  have h := ringScaledBlockMassReadout_le_exp_absIncrementDist hL hW y x t
  simpa only [abs_sub_comm (y.val _)] using h

end NHBandPoisson
