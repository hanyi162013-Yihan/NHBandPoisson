module

public import NHBandPoisson.PoissonBandwidthQuarterRoot

/-! The mesh and boundary-scale contributions are balanced by a grid
with side resolution of order the square root of the matrix size. -/

@[expose] public section

namespace NHBandPoisson

theorem exists_poissonGridResolution_le_quarterRoot {W N : ℕ}
    (hW : 1≤W) (hN : 1≤N) (hLog : 1≤Real.log (N:ℝ)) (hβ : poissonBandwidthRatio W N≤1) :
    let γ := poissonBandwidthRatio W N^(1/4:ℝ)
    ∃ m : ℕ,0<m ∧ m≤N ∧ (m:ℝ)/(N:ℝ)≤2*γ ∧ (m:ℝ)⁻¹≤γ := by
  intro γ
  let a := Real.sqrt (N:ℝ)
  let m := ⌈a⌉₊
  have hNr₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hNr₀ := zero_lt_one.trans_le hNr₁
  have ha₁ : 1≤a := Real.one_le_sqrt.mpr hNr₁
  have ha₀ := zero_lt_one.trans_le ha₁
  have haM : a≤(m:ℝ) := Nat.le_ceil a
  have hm₀ : 0<m := by exact_mod_cast ha₀.trans_le haM
  have hmN : m≤N := Nat.ceil_le.mpr (Real.sqrt_le_self_iff.mpr (.inr hNr₁))
  have hm₂ : (m:ℝ)≤2*a :=
    (Nat.ceil_lt_add_one ha₀.le).le.trans (by linarith only [ha₁])
  have hβ₀ : 0≤poissonBandwidthRatio W N := poissonBandwidthRatio_nonneg W hN
  have hInv : a⁻¹≤poissonBandwidthRatio W N := by
    unfold poissonBandwidthRatio a
    rw [← one_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hWr : (1:ℝ)≤W := by exact_mod_cast hW
    exact one_le_mul_of_one_le_of_one_le hWr (Real.one_le_rpow hLog (by norm_num))
  have hInvγ : a⁻¹≤γ := by
    unfold γ
    rw [← sqrt_sqrt_eq_rpow_quarter hβ₀]
    exact hInv.trans (roots_le_quarterRoot hβ₀ hβ).1
  refine ⟨m,hm₀,hmN,?_,(inv_anti₀ ha₀ haM).trans hInvγ⟩
  calc
    _≤(2*a)/(N:ℝ) := div_le_div_of_nonneg_right hm₂ hNr₀.le
    _=2*a⁻¹ := by
      have haSq : a^2=(N:ℝ) := Real.sq_sqrt hNr₀.le
      rw [← haSq]
      field_simp [ha₀.ne']
    _≤_ := mul_le_mul_of_nonneg_left hInvγ (by norm_num)

end NHBandPoisson
