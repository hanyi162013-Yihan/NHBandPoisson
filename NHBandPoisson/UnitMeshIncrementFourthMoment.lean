module

public import NHBandPoisson.UnitMeshInterpolation
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A quadratic fourth-moment bound for all integer blocks extends
to the increments of their continuous interpolation. -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private theorem abs_pow_four (x : ℝ) : |x|^4 = x^4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]

theorem add_three_pow_four_le (a b c : ℝ) :
    (a+b+c)^4 ≤ 27*(a^4+b^4+c^4) := by
  let x : Fin 3 → ℝ := Fin.cases |a| (Fin.cases |b| (fun _ ↦ |c|))
  have h : ∀ (j : Fin 3), 0 ≤ x j := by
    intro j
    fin_cases j <;> exact abs_nonneg _
  have hB := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=x) (fun i _ ↦ h i) 3
  have hSum : (∑ i, x i) = |a|+|b|+|c| := by
    simp only [Fin.sum_univ_succ,x,Fin.cases_zero,Fin.cases_succ]
    ring
  have hPow : (∑ i, (x i)^4) = a^4+b^4+c^4 := by
    simp only [Fin.sum_univ_succ,x,Fin.cases_zero,Fin.cases_succ,abs_pow_four]
    ring
  rw [Finset.card_univ,Fintype.card_fin,hSum,hPow] at hB
  calc
    _ = |a+b+c|^4 := (abs_pow_four _).symm
    _ ≤ (|a|+|b|+|c|)^4 := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le (a+b) c).trans (add_le_add_left (abs_add_le a b) _)) 4
    _ ≤ _ := by norm_num at hB ⊢; exact hB

theorem integrable_add_three_pow_four_and_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXI : Integrable (fun p ↦ (X p)^4) μ) (hYI : Integrable (fun p ↦ (Y p)^4) μ)
    (hZI : Integrable (fun p ↦ (Z p)^4) μ) :
    Integrable (fun p ↦ (X p+Y p+Z p)^4) μ ∧
      (∫ p, (X p+Y p+Z p)^4 ∂μ) ≤
        27*((∫ p, (X p)^4 ∂μ)+(∫ p, (Y p)^4 ∂μ)+(∫ p, (Z p)^4 ∂μ)) := by
  have h := ((hXI.add hYI).add hZI).const_mul (27:ℝ)
  have h' : Integrable (fun p ↦ (X p+Y p+Z p)^4) μ := by
    refine h.mono' (((hX.add hY).add hZ).pow_const 4).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact add_three_pow_four_le _ _ _
  refine ⟨h', (integral_mono h' h (fun p ↦ add_three_pow_four_le (X p) (Y p) (Z p))).trans_eq ?_⟩
  have h₁ := integral_add (hXI.add hYI) hZI
  have h₂ := integral_add hXI hYI
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_const_mul]
  simp only [Pi.add_apply,h₁,h₂]

private theorem pow_four_le_sq_of_le_one_and_le {c d : ℝ}
    (hc : 0 ≤ c) (h₁ : c ≤ 1) (hd : c ≤ d) : c^4 ≤ d^2 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg c) _ 2
  have he : c^2 ≤ c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr h₁)]
  exact he.trans hd

set_option maxHeartbeats 4000000 in
theorem integrable_unitMeshInterpolation_sub_four_and_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {B : ℝ} (hB : 0 ≤ B)
    (hBlock : ∀ i k : ℕ,
      Integrable (fun p ↦ (∑ j ∈ Finset.range k, X (i+j) p)^4) μ ∧
      (∫ p, (∑ j ∈ Finset.range k, X (i+j) p)^4 ∂μ) ≤ B*(k:ℝ)^2)
    {n : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ n) :
    let F (p : Ω) := unitMeshInterpolation n (fun j ↦ X j p) v-
      unitMeshInterpolation n (fun j ↦ X j p) u
    Integrable (fun p ↦ (F p)^4) μ ∧ (∫ p, (F p)^4 ∂μ) ≤ 81*B*(v-u)^2 := by
  intro F
  have hSingle (i : ℕ) : Integrable (fun p ↦ (X i p)^4) μ ∧
      (∫ p, (X i p)^4 ∂μ) ≤ B := by
    simpa using hBlock i 1
  let i := ⌊u⌋₊
  let j := ⌊v⌋₊
  have hi : (i:ℝ) ≤ u := Nat.floor_le hu
  have hj : (j:ℝ) ≤ v := Nat.floor_le (hu.trans huv)
  have hi₁ : u < (i:ℝ)+1 := Nat.lt_floor_add_one u
  have hj₁ : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
  have hIJ : i ≤ j := Nat.floor_mono huv
  have hTerm (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hc₂ : c ≤ v-u) :
      Integrable (fun p ↦ (c*X m p)^4) μ ∧
      (∫ p, (c*X m p)^4 ∂μ) ≤ B*(v-u)^2 := by
    simp only [mul_pow]
    refine ⟨(hSingle m).1.const_mul _,?_⟩
    rw [integral_const_mul]
    calc
      _ ≤ c^4*B := mul_le_mul_of_nonneg_left (hSingle m).2 (by positivity)
      _ ≤ _ := by
        rw [mul_comm (c^4)]
        exact mul_le_mul_of_nonneg_left (pow_four_le_sq_of_le_one_and_le hc hc₁ hc₂) hB
  rcases hIJ.eq_or_lt with he | hlt
  · have hF (p : Ω) : F p = (v-u)*X i p :=
      unitMeshInterpolation_sub_of_same_floor (fun m ↦ X m p) hu huv hv he
    have hc : v-u ≤ 1 := by rw [← he] at hj₁; linarith
    simp only [hF]
    exact ⟨(hTerm i (v-u) (sub_nonneg.mpr huv) hc le_rfl).1,
      (hTerm i (v-u) (sub_nonneg.mpr huv) hc le_rfl).2.trans (by nlinarith [mul_nonneg hB (sq_nonneg (v-u))])⟩
  · let l := (i:ℝ)+1-u
    let r := v-(j:ℝ)
    let k := j-(i+1)
    have hC : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hk : (k:ℝ) = (j:ℝ)-((i:ℝ)+1) := by
      unfold k
      rw [Nat.cast_sub (Nat.succ_le_of_lt hlt),Nat.cast_succ]
    let Y (p : Ω) := ∑ d ∈ Finset.range k, X (i+1+d) p
    have hF (p : Ω) : F p = l*X i p+Y p+r*X j p :=
      unitMeshInterpolation_sub_of_floor_lt (fun m ↦ X m p) hu huv hv hlt
    have hL := hTerm i l (by dsimp [l]; linarith) (by dsimp [l]; linarith) (by dsimp [l]; linarith)
    have hR := hTerm j r (by dsimp [r]; linarith) (by dsimp [r]; linarith) (by dsimp [r]; linarith)
    have hY : Measurable Y := Finset.measurable_fun_sum _ (fun m _ ↦ hX (i+1+m))
    have hYI : Integrable (fun p ↦ (Y p)^4) μ := (hBlock (i+1) k).1
    have hYB : (∫ p, (Y p)^4 ∂μ) ≤ B*(v-u)^2 :=
      (hBlock (i+1) k).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2) hB)
    have h := integrable_add_three_pow_four_and_le ((hX i).const_mul l) hY
      ((hX j).const_mul r) hL.1 hYI hR.1
    simp only [hF]
    exact ⟨h.1,h.2.trans (by linarith [hL.2,hYB,hR.2])⟩

end NHBandPoisson
