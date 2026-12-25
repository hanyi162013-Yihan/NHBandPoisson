module

public import NHBandPoisson.GinibreCyclicAngularWindow
public import NHBandPoisson.GinibreAngularMixedCubicLp

/-! The full cyclic cubic and its truncation differ by a geometrically
small sum. This estimate uses only the sixth moments of individual steps. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 1700000 in
theorem eLpNorm_ginibreCyclicAngularCubic_tail_finset_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : J → Ω → M) (hz : ∀ i, MemLp (z i) 6 μ)
    {v a r : ℝ} (hv : 0 ≤ v) (hNorm : ∀ i, eLpNorm (z i) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hr : r < 1) {K N : ℕ} (hKN : K ≤ N) (s : Finset J) :
    let B := v/(1-r)
    let T (x : Ω) := (∑ i ∈ s, ginibreCyclicAngularCubic a N (fun j ↦ z j x) i) -
      (∑ i ∈ s, ginibreCyclicAngularCubic a K (fun j ↦ z j x) i)
    MemLp T 2 μ ∧ eLpNorm T 2 μ ≤ ENNReal.ofReal ((s.card:ℝ)*(192*(k:ℝ)*B^3*r^K)) := by
  intro B T
  let p : J → J := (finRotate L).symm
  let F (q : ℕ) (i : J) (x : Ω) := ginibreCyclicGeometricSum p a q (fun j ↦ z j x) i
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := div_nonneg hv (sub_pos.mpr hr).le
  have hA (q : ℕ) (i : J) : AEStronglyMeasurable (F q i) μ := by
    simp only [F,← ginibreCyclicGeometricWindow_zero]
    exact (memLp_ginibreCyclicGeometricWindow z hz p a 0 q i).aestronglyMeasurable
  have hN (q : ℕ) (i : J) : eLpNorm (F q i) 6 μ ≤ ENNReal.ofReal B := by
    simp only [F,← ginibreCyclicGeometricWindow_zero]
    refine (eLpNorm_ginibreCyclicGeometricWindow_le (by norm_num) z hNorm p ha hr 0 q i).trans_eq ?_
    rw [pow_zero,one_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hr).le)]
    congr 1
    unfold B
    rw [div_eq_mul_inv,mul_comm]
  have hK (i : J) : eLpNorm (F N i-F K i) 6 μ ≤ ENNReal.ofReal (B*r^K) := by
    change eLpNorm (fun x ↦ F N i x-F K i x) 6 μ ≤ _
    simp only [F,ginibreCyclicGeometricSum_sub_eq_window p a hKN]
    refine (eLpNorm_ginibreCyclicGeometricWindow_le (by norm_num) z hNorm p ha hr K N i).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr₀ _) (inv_nonneg.mpr (sub_pos.mpr hr).le))]
    congr 1
    unfold B
    simp only [div_eq_mul_inv]
    ring
  let U (i : J) (x : Ω) := (ginibreAngularMixedCubic (F N (p i) x) (F N i x)).re -
    (ginibreAngularMixedCubic (F K (p i) x) (F K i x)).re
  let V := 192*(k:ℝ)*B^3*r^K
  have hUV (i : J) : eLpNorm (U i) 2 μ ≤ ENNReal.ofReal V := by
    refine (eLpNorm_ginibreAngularMixedCubic_difference_of_uniform
      (hA N (p i)) (hA N i) (hA K (p i)) (hA K i) hB
      (mul_nonneg hB (pow_nonneg hr₀ _)) (hN _ _) (hN _ _) (hN _ _) (hN _ _)
      (hK _) (hK _)).trans_eq ?_
    congr 1
    unfold V
    ring
  have hT : T = ∑ i ∈ s, U i := by
    funext x
    rw [Finset.sum_apply]
    unfold T U ginibreCyclicAngularCubic F p
    rw [Finset.sum_sub_distrib]
  rw [hT]
  have hBd : eLpNorm (∑ i ∈ s, U i) 2 μ ≤ ENNReal.ofReal ((s.card:ℝ)*V) := by
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, ENNReal.ofReal V := Finset.sum_le_sum fun i _ ↦ hUV i
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by unfold V; positivity)]
        congr 1
        simp [nsmul_eq_mul]
  exact ⟨hBd.trans_lt ENNReal.ofReal_lt_top,hBd⟩

set_option maxHeartbeats 1700000 in
theorem eLpNorm_ginibreCyclicAngularCubic_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : J → Ω → M) (hz : ∀ i, MemLp (z i) 6 μ)
    {v a r : ℝ} (hv : 0 ≤ v) (hNorm : ∀ i, eLpNorm (z i) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hr : r < 1) {K N : ℕ} (hKN : K ≤ N) :
    let B := v/(1-r)
    let T (x : Ω) := (∑ i : J, ginibreCyclicAngularCubic a N (fun j ↦ z j x) i) -
      (∑ i : J, ginibreCyclicAngularCubic a K (fun j ↦ z j x) i)
    MemLp T 2 μ ∧ eLpNorm T 2 μ ≤ ENNReal.ofReal ((L:ℝ)*(192*(k:ℝ)*B^3*r^K)) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    eLpNorm_ginibreCyclicAngularCubic_tail_finset_le z hz hv hNorm ha hr hKN Finset.univ

theorem eLpNorm_ginibreCyclicAngularCubic_finset_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (z : J→Ω→M) (hz : ∀ i,MemLp (z i) 6 μ)
    {v a r : ℝ} (hv : 0≤v) (hNorm : ∀ i,eLpNorm (z i) 6 μ≤ENNReal.ofReal v)
    (ha : |a|≤r) (hr : r<1) (N : ℕ) (s : Finset J) :
    let F (x : Ω) := ∑ i∈s,ginibreCyclicAngularCubic a N (fun j ↦ z j x) i
    let B := 192*(k:ℝ)*(v/(1-r))^3
    MemLp F 2 μ ∧ eLpNorm F 2 μ≤ENNReal.ofReal ((s.card:ℝ)*B) := by
  intro F B
  have hZero (w : J→M) (i : J) : ginibreCyclicAngularCubic a 0 w i=0 := by
    simp [ginibreCyclicAngularCubic,ginibreCyclicGeometricSum,ginibreAngularMixedCubic]
  simpa only [hZero,Finset.sum_const_zero,sub_zero,pow_zero,mul_one,F,B] using
    eLpNorm_ginibreCyclicAngularCubic_tail_finset_le z hz hv hNorm ha hr (Nat.zero_le N) s

theorem ginibreQuarterGeometricTail_le {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (L : ℕ) :
    (L:ℝ)*r^(L/4) ≤ 4*(1-r)⁻¹ := by
  let n := L/4
  have hL : (L:ℝ) ≤ 4*((n:ℝ)+1) := by
    exact_mod_cast (show L ≤ 4*(n+1) by unfold n; omega)
  have hN : ((n:ℝ)+1)*r^n ≤ (1-r)⁻¹ := by
    calc
      _ = ∑ _d ∈ Finset.range (n+1), r^n := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.range (n+1), r^d := Finset.sum_le_sum fun d hd ↦
        pow_le_pow_of_le_one hr₀ hr.le (by have := Finset.mem_range.mp hd; omega)
      _ ≤ _ := by
        simpa only [← Nat.Ico_zero_eq_range,pow_zero,one_mul] using
          sum_pow_ginibreCausalTail_le hr₀ hr 0 (n+1)
  change (L:ℝ)*r^n ≤ _
  calc
    _ ≤ (4*((n:ℝ)+1))*r^n := mul_le_mul_of_nonneg_right hL (pow_nonneg hr₀ _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN (by norm_num)

end NHBandPoisson
