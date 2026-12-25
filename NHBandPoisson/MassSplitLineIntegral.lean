module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Mass splitting on a line of tilted profiles. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- The integral of the majorant from keeping only the two tilted groups
and the fixed mass in the denominator. -/
theorem lintegral_two_mass_tilt {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    (∫⁻ t : ℝ, ENNReal.ofReal (A * B * Real.exp t / (C + B * Real.exp t) ^ 2)) =
      ENNReal.ofReal (A / C) := by
  let f (t : ℝ) := C + B * Real.exp t
  have hf (t : ℝ) : HasDerivAt f (B * Real.exp t) t := by
    unfold f
    exact (Real.hasDerivAt_exp t).const_mul B |>.const_add C
  have hfinj : Function.Injective f := by
    intro x y h
    apply Real.exp_injective
    exact mul_left_cancel₀ hB.ne' (add_left_cancel h)
  have himage : f '' (Set.univ : Set ℝ) = Ioi C := by
    ext u
    constructor
    · rintro ⟨t, _, rfl⟩
      exact lt_add_of_pos_right _ (mul_pos hB (Real.exp_pos _))
    · intro hu
      have hp : 0 < (u - C) / B := div_pos (sub_pos.mpr hu) hB
      refine ⟨Real.log ((u - C) / B), mem_univ _, ?_⟩
      unfold f
      rw [Real.exp_log hp, mul_comm B, div_mul_cancel₀ _ hB.ne', add_sub_cancel]
  have hI : (∫⁻ u in Ioi C, ENNReal.ofReal (A / u ^ 2)) = ENNReal.ofReal (A / C) := by
    have hinv (u : ℝ) : u ^ (-2 : ℝ) = (u ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    have hInt := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hC).const_mul A
    have hval := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hC
    simp only [hinv] at hInt hval
    have hval' : (∫ u in Ioi C, (u ^ (2 : ℕ))⁻¹) = C⁻¹ := by
      norm_num [Real.rpow_neg, hC.le] at hval
      exact hval
    simp_rw [div_eq_mul_inv]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun u ↦
      mul_nonneg hA (inv_nonneg.mpr (sq_nonneg u))), integral_const_mul, hval']
  have hx := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := (Set.univ : Set ℝ)) MeasurableSet.univ (fun t _ ↦ (hf t).hasDerivWithinAt)
    hfinj.injOn (fun u ↦ ENNReal.ofReal (A / u ^ 2))
  rw [himage, hI, Measure.restrict_univ] at hx
  rw [hx]
  apply lintegral_congr
  intro t
  have h : 0 ≤ B * Real.exp t := (mul_pos hB (Real.exp_pos _)).le
  rw [abs_of_nonneg h, ← ENNReal.ofReal_mul h]
  unfold f
  congr 1
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unnormalized masses after translating the log profile. -/
noncomputable def lineMass (m h : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  m i * Real.exp (t * h i)

/-- The normalized mass of a set along the same profile line. -/
noncomputable def lineMassShare (m h : I → ℝ) (t : ℝ) (S : Finset I) : ℝ :=
  (∑ i ∈ S, lineMass m h t i) / ∑ i, lineMass m h t i

omit [Fintype I] [DecidableEq I] in
theorem lineMass_nonneg (m h : I → ℝ) (hm : ∀ i, 0 ≤ m i) (t : ℝ) (i : I) :
    0 ≤ lineMass m h t i := mul_nonneg (hm i) (Real.exp_pos _).le

omit [DecidableEq I] in
theorem lineMassShare_zero (m h : I → ℝ) (S : Finset I) :
    lineMassShare m h 0 S = (∑ i ∈ S, m i) / ∑ i, m i := by
  simp only [lineMassShare, lineMass, zero_mul, Real.exp_zero, mul_one]

/-- If two disjoint groups in `H` have tilt zero and one and the complement
of `H` has tilt zero, the integrated mass product is at most the mass of `H`
in the starting profile. -/
theorem lintegral_lineMassShare_mul_le (m h : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hTot : 0 < ∑ i, m i) (A B H : Finset I) (hA : A ⊆ H) (hB : B ⊆ H)
    (hAB : Disjoint A B) (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1)
    (hC : ∀ i ∈ Hᶜ, h i = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal (lineMassShare m h t A * lineMassShare m h t B)) ≤
      ENNReal.ofReal (lineMassShare m h 0 H) := by
  let a := ∑ i ∈ A, m i
  let b := ∑ i ∈ B, m i
  let c := ∑ i ∈ Hᶜ, m i
  let η := ∑ i ∈ H, m i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hm i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ hm i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ hm i
  have hη : 0 ≤ η := Finset.sum_nonneg fun i _ ↦ hm i
  have hA' (t : ℝ) : (∑ i ∈ A, lineMass m h t i) = a := by
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, h₀ i hi]
  have hB' (t : ℝ) : (∑ i ∈ B, lineMass m h t i) = b * Real.exp t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, h₁ i hi]
  have hC' (t : ℝ) : (∑ i ∈ Hᶜ, lineMass m h t i) = c := by
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, hC i hi]
  by_cases hza : a = 0
  · simp [lineMassShare, hA', hza]
  by_cases hzb : b = 0
  · simp [lineMassShare, hB', hzb]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hza)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hzb)
  have hac : 0 < a + c := add_pos_of_pos_of_nonneg hap hc
  have hsum : η + c = ∑ i, m i := Finset.sum_add_sum_compl H m
  have hmass : a ≤ η := Finset.sum_le_sum_of_subset_of_nonneg hA (fun i _ _ ↦ hm i)
  have hpart (t : ℝ) : a + c + b * Real.exp t ≤ ∑ i, lineMass m h t i := by
    have hd : Disjoint (A ∪ B) Hᶜ :=
      Finset.disjoint_left.mpr (fun i hi hj ↦ (Finset.mem_compl.mp hj)
        ((Finset.mem_union.mp hi).elim (fun hi ↦ hA hi) (fun hi ↦ hB hi)))
    calc
      _ = ∑ i ∈ (A ∪ B) ∪ Hᶜ, lineMass m h t i := by
        rw [Finset.sum_union hd, Finset.sum_union hAB, hA', hB', hC']
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        lineMass_nonneg m h hm t i
  calc
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (a * b * Real.exp t / (a + c + b * Real.exp t) ^ 2) := by
      apply lintegral_mono
      intro t
      apply ENNReal.ofReal_le_ofReal
      rw [lineMassShare, lineMassShare, hA', hB', div_mul_div_comm, ← pow_two, ← mul_assoc]
      have hp : 0 < a + c + b * Real.exp t := add_pos hac (mul_pos hbp (Real.exp_pos _))
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
        (pow_le_pow_left₀ hp.le (hpart t) 2)
    _ = ENNReal.ofReal (a / (a + c)) := lintegral_two_mass_tilt ha hbp hac
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [lineMassShare_zero, ← hsum]
      apply (div_le_div_iff₀ hac (hsum ▸ hTot)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmass) hc]

end NHBandPoisson
