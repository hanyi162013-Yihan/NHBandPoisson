module

public import NHBandPoisson.GrowingDensityBetaMomentRecurrence

/-! The exact Beta recurrence yields the uniform moment expansion through
order `1/W`, including the next moment needed for differentiation. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem growingDensityScaledBetaMoment_le {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (hW : 2 ≤ δ*((n:ℝ)+2)) {t : ℝ} (ht : t ∈ Icc 0 (1-δ)) (a : ℕ) :
    growingDensityScaledBetaMoment n a t ≤ 2*(a.factorial:ℝ)/δ^(a+1) := by
  let w : ℝ := (n:ℝ)+2
  let J (k : ℕ) := growingDensityScaledBetaMoment n k t
  have hw : 0 < w := by dsimp [w]; positivity
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1-δ := ht.2
  have hJ (k : ℕ) : 0 ≤ J k := growingDensityScaledBetaMoment_nonneg n k t
  change J a ≤ _
  induction a with
  | zero =>
    have hRec := growingDensityScaledBetaMoment_zero_recurrence n t
    change (1-t-1/w)*J 0 = 1-1/w-t*J 1/w at hRec
    have hHalf : 1/w ≤ δ/2 := (div_le_iff₀ hw).mpr (by linarith only [hW])
    have hMul := mul_le_mul_of_nonneg_right (show δ/2 ≤ 1-t-1/w by linarith) (hJ 0)
    have hErr : 0 ≤ 1/w+t*J 1/w := by positivity [hJ 1]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    apply (le_div_iff₀ hδ).mpr
    linarith only [hRec, hMul, hErr]
  | succ a ih =>
    have hRec := growingDensityScaledBetaMoment_succ_recurrence n a t
    change (1-t+(a:ℝ)/w)*J (a+1) = ((a:ℝ)+1)*J a-t*J (a+2)/w at hRec
    have hCoef : δ ≤ 1-t+(a:ℝ)/w := by linarith [div_nonneg (Nat.cast_nonneg a) hw.le]
    have hMul := mul_le_mul_of_nonneg_right hCoef (hJ (a+1))
    have hErr : 0 ≤ t*J (a+2)/w := by positivity [hJ (a+2)]
    calc
      J (a+1) ≤ (((a:ℝ)+1)*J a)/δ := (le_div_iff₀ hδ).mpr (by linarith only [hRec,hMul,hErr])
      _ ≤ (((a:ℝ)+1)*(2*(a.factorial:ℝ)/δ^(a+1)))/δ := by gcongr
      _ = _ := by simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                  pow_succ δ (a+1)]; ring

/-- The explicit first correction of the zeroth moment. -/
def growingDensityBetaFirstCorrection (t : ℝ) : ℝ :=
  2/(1-t)^2-1/(1-t)^3-1/(1-t)

/-- The derivative of the first correction. -/
def growingDensityBetaFirstCorrectionSlope (t : ℝ) : ℝ :=
  4/(1-t)^3-3/(1-t)^4-1/(1-t)^2

theorem exists_growingDensityScaledBetaMoment_expansion {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 (1-δ) → 2 ≤ δ*((n:ℝ)+2) →
      let w : ℝ := (n:ℝ)+2
      let s := 1-t
      let J (a : ℕ) := growingDensityScaledBetaMoment n a t
      |J 0-(1/s+growingDensityBetaFirstCorrection t/w)| ≤ C/w^2 ∧
      |J 1-1/s^2| ≤ C/w ∧
      |J 1-(1/s^2+growingDensityBetaFirstCorrectionSlope t/w)| ≤ C/w^2 ∧
      |J 2-2/s^3| ≤ C/w := by
  let M := 2/δ+2/δ^2+4/δ^3+12/δ^4
  let A₀ := (2*M+1)/δ
  let A₁ := (A₀+M)/δ
  let A₂ := (2*A₁+2*M)/δ
  let B₀ := (A₀+A₁)/δ
  let B₁ := (B₀+A₂)/δ
  have hM : 0 < M := by dsimp [M]; positivity
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  refine ⟨A₁+A₂+B₀+B₁, by positivity, ?_⟩
  intro n t ht hWidth w s J
  have hw : 0 < w := by dsimp [w]; positivity
  have hs : 0 < s := hδ.trans_le (by dsimp [s]; linarith [ht.2])
  have hsδ : δ ≤ s := by dsimp [s]; linarith [ht.2]
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2.trans (by linarith)
  have hn (a : ℕ) : 0 ≤ J a := growingDensityScaledBetaMoment_nonneg n a t
  have hB (a : ℕ) : J a ≤ 2*(a.factorial:ℝ)/δ^(a+1) :=
    growingDensityScaledBetaMoment_le hδ n hWidth ht a
  have hJ₀ : J 0 ≤ M := (hB 0).trans (by
    norm_num; dsimp [M]; linarith [show 0 ≤ 2/δ^2 by positivity,
      show 0 ≤ 4/δ^3 by positivity, show 0 ≤ 12/δ^4 by positivity])
  have hJ₁ : J 1 ≤ M := (hB 1).trans (by
    norm_num [Nat.factorial]; dsimp [M]; linarith [show 0 ≤ 2/δ by positivity,
      show 0 ≤ 4/δ^3 by positivity, show 0 ≤ 12/δ^4 by positivity])
  have hJ₂ : J 2 ≤ M := (hB 2).trans (by
    norm_num [Nat.factorial]; dsimp [M]; linarith [show 0 ≤ 2/δ by positivity,
      show 0 ≤ 2/δ^2 by positivity, show 0 ≤ 12/δ^4 by positivity])
  have hJ₃ : J 3 ≤ M := (hB 3).trans (by
    norm_num [Nat.factorial]; dsimp [M]; linarith [show 0 ≤ 2/δ by positivity,
      show 0 ≤ 2/δ^2 by positivity, show 0 ≤ 4/δ^3 by positivity])
  have hRec₀ : (s-1/w)*J 0 = 1-1/w-t*J 1/w := growingDensityScaledBetaMoment_zero_recurrence n t
  have hRec₁ : s*J 1 = J 0-t*J 2/w := by
    simpa only [Nat.cast_zero, zero_div, add_zero, zero_add, one_mul] using
      growingDensityScaledBetaMoment_succ_recurrence n 0 t
  have hRec₂ : (s+1/w)*J 2 = 2*J 1-t*J 3/w := by
    convert growingDensityScaledBetaMoment_succ_recurrence n 1 t using 1 <;> norm_num [s, w, J]
  have hE₀ : |J 0-1/s| ≤ A₀/w := by
    have h : J 0-1/s=(J 0-1-t*J 1)/(w*s) := by
      field_simp [hw.ne',hs.ne'] at hRec₀ ⊢
      linear_combination hRec₀
    rw [h, abs_div, abs_of_pos (mul_pos hw hs)]
    have hNum : |J 0-1-t*J 1| ≤ 2*M+1 := by
      have h := abs_sub (J 0-1) (t*J 1)
      have h' := abs_sub (J 0) (1:ℝ)
      rw [abs_of_nonneg (hn 0), abs_one] at h'
      rw [abs_of_nonneg (mul_nonneg ht₀ (hn 1))] at h
      linarith only [h,h',hJ₀,(mul_le_of_le_one_left (hn 1) ht₁).trans hJ₁]
    calc
      _ ≤ (2*M+1)/(w*δ) := div_le_div₀ (by positivity) hNum
        (by positivity) (mul_le_mul_of_nonneg_left hsδ hw.le)
      _ = _ := by dsimp only [A₀]; ring
  have hE₁ : |J 1-1/s^2| ≤ A₁/w := by
    have h : J 1-1/s^2=(J 0-1/s-t*J 2/w)/s := by
      field_simp [hw.ne',hs.ne'] at hRec₁ ⊢
      linear_combination s*hRec₁
    rw [h, abs_div, abs_of_pos hs]
    have hNum : |J 0-1/s-t*J 2/w| ≤ (A₀+M)/w := by
      have h := abs_sub (J 0-1/s) (t*J 2/w)
      rw [abs_of_nonneg (div_nonneg (mul_nonneg ht₀ (hn 2)) hw.le)] at h
      rw [add_div]
      exact h.trans (add_le_add hE₀
        (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (hn 2) ht₁).trans hJ₂) hw.le))
    calc
      _ ≤ ((A₀+M)/w)/δ := div_le_div₀ (by positivity) hNum hδ hsδ
      _ = _ := by dsimp only [A₁]; ring
  have hE₂ : |J 2-2/s^3| ≤ A₂/w := by
    have h : J 2-2/s^3=(2*(J 1-1/s^2)-(J 2+t*J 3)/w)/s := by
      field_simp [hw.ne',hs.ne'] at hRec₂ ⊢
      linear_combination s^2*hRec₂
    rw [h, abs_div, abs_of_pos hs]
    have hNum : |2*(J 1-1/s^2)-(J 2+t*J 3)/w| ≤ (2*A₁+2*M)/w := by
      have h := abs_sub (2*(J 1-1/s^2)) ((J 2+t*J 3)/w)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_nonneg (div_nonneg (add_nonneg (hn 2) (mul_nonneg ht₀ (hn 3))) hw.le)] at h
      have hUpper : J 2+t*J 3 ≤ 2*M := by
        linarith only [hJ₂,(mul_le_of_le_one_left (hn 3) ht₁).trans hJ₃]
      calc
        _ ≤ 2*(A₁/w)+(2*M)/w := h.trans (add_le_add
          (mul_le_mul_of_nonneg_left hE₁ (by norm_num)) (div_le_div_of_nonneg_right hUpper hw.le))
        _ = _ := by ring
    calc
      _ ≤ ((2*A₁+2*M)/w)/δ := div_le_div₀ (by positivity) hNum hδ hsδ
      _ = _ := by dsimp only [A₂]; ring
  have hC₀ : growingDensityBetaFirstCorrection t = (1/s-1-t/s^2)/s := by
    unfold growingDensityBetaFirstCorrection
    have h : 1-t ≠ 0 := hs.ne'
    dsimp only [s]
    field_simp [h]
    ring
  have hC₁ : growingDensityBetaFirstCorrectionSlope t =
      (growingDensityBetaFirstCorrection t-2*t/s^3)/s := by
    unfold growingDensityBetaFirstCorrectionSlope growingDensityBetaFirstCorrection
    have h : 1-t ≠ 0 := hs.ne'
    dsimp only [s]
    field_simp [h]
    ring
  have hR₀ : |J 0-(1/s+growingDensityBetaFirstCorrection t/w)| ≤ B₀/w^2 := by
    have h : J 0-(1/s+growingDensityBetaFirstCorrection t/w) =
        ((J 0-1/s)-t*(J 1-1/s^2))/(w*s) := by
      rw [hC₀]
      field_simp [hw.ne',hs.ne'] at hRec₀ ⊢
      linear_combination s^2*hRec₀
    rw [h, abs_div, abs_of_pos (mul_pos hw hs)]
    have hNum : |(J 0-1/s)-t*(J 1-1/s^2)| ≤ (A₀+A₁)/w := by
      refine (abs_sub _ _).trans ?_
      rw [add_div, abs_mul, abs_of_nonneg ht₀]
      exact add_le_add hE₀ ((mul_le_of_le_one_left (abs_nonneg _) ht₁).trans hE₁)
    calc
      _ ≤ ((A₀+A₁)/w)/(w*δ) := div_le_div₀ (by positivity) hNum
        (by positivity) (mul_le_mul_of_nonneg_left hsδ hw.le)
      _ = _ := by dsimp only [B₀]; ring
  have hR₁ : |J 1-(1/s^2+growingDensityBetaFirstCorrectionSlope t/w)| ≤ B₁/w^2 := by
    have h : J 1-(1/s^2+growingDensityBetaFirstCorrectionSlope t/w) =
        ((J 0-(1/s+growingDensityBetaFirstCorrection t/w))-t*(J 2-2/s^3)/w)/s := by
      rw [hC₁]
      field_simp [hw.ne',hs.ne'] at hRec₁ ⊢
      linear_combination s^3*hRec₁
    rw [h, abs_div, abs_of_pos hs]
    have hNum : |(J 0-(1/s+growingDensityBetaFirstCorrection t/w))-t*(J 2-2/s^3)/w| ≤ (B₀+A₂)/w^2 := by
      refine (abs_sub _ _).trans ?_
      rw [add_div]
      apply add_le_add hR₀
      rw [abs_div, abs_of_pos hw, abs_mul, abs_of_nonneg ht₀, pow_two, ← div_div]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) ht₁).trans hE₂) hw.le
    calc
      _ ≤ ((B₀+A₂)/w^2)/δ := div_le_div₀ (by positivity) hNum hδ hsδ
      _ = _ := by dsimp only [B₁]; ring
  exact ⟨hR₀.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),
    hE₁.trans (div_le_div_of_nonneg_right (by linarith) hw.le),
    hR₁.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),
    hE₂.trans (div_le_div_of_nonneg_right (by linarith) hw.le)⟩

end NHBandPoisson
