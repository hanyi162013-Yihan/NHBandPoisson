module

public import NHBandPoisson.GrowingDensityBetaMomentAsymptotics

/-! The exact Beta recurrence factors out the bulk radius from the error
in the conditional radial response. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

theorem growingDensityPinBeta_normalizer_lower (n : ℕ) {v t : ℝ}
    (hv : -1 ≤ v) (ht : 0 ≤ t) :
    1+v/((n:ℝ)+2) ≤ growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t := by
  have h0 : growingDensityPinBetaMoment n 0 0 = 1 := by
    simpa [growingDensityPinBetaMoment] using integral_growingDensityPinBeta n
  have h1 : growingDensityPinBetaMoment n 1 0 = 1/((n:ℝ)+2) := by
    simpa [growingDensityPinBetaMoment] using integral_growingDensityPinBeta_mul n
  calc
    _ = growingDensityPinBetaMoment n 0 0+v*growingDensityPinBetaMoment n 1 0 := by
      rw [h0, h1, mul_one_div]
    _ ≤ _ := by
      rw [← growingDensityPinBeta_weight_normalizer, ← growingDensityPinBeta_weight_normalizer]
      have hC (s : ℝ) : Continuous (fun u ↦ growingDensityPinBeta n u*(1+v*u)*
          Real.exp (((n:ℝ)+2)*s*u)) := by unfold growingDensityPinBeta; fun_prop
      apply intervalIntegral.integral_mono_on zero_le_one ((hC 0).intervalIntegrable _ _)
        ((hC t).intervalIntegrable _ _)
      intro u hu
      have hU : 0 ≤ u := hu.1
      have hB : 0 ≤ growingDensityPinBeta n u := by
        unfold growingDensityPinBeta
        positivity [sub_nonneg.mpr hu.2]
      have hLin : 0 ≤ 1+v*u := by linarith [mul_le_mul_of_nonneg_right hv hU, hu.2]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hLin)
      apply Real.exp_le_exp.mpr
      simp only [mul_zero, zero_mul]
      positivity

/-- The first-order conditional response has a uniform `t/W²` error
throughout the bulk range. This includes the exact identity at `t = 0`. -/
theorem exists_growingDensityPinBeta_quotient_expansion {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (n : ℕ) (v t : ℝ), -1 ≤ v → |v| ≤ M → t ∈ Icc 0 (1-δ) →
      2 ≤ δ*((n:ℝ)+2) →
      let w : ℝ := (n:ℝ)+2
      |(1+v/w)/(growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t)-
        (1-t+(t^2/(1-t)-t*v)/w)| ≤ C*t/w^2 := by
  let B := 2/δ+2/δ^2+4/δ^3
  let K := B/δ + 4*(1+M)*B + M*B + M*B*(1/δ+1+M)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨2*K, by positivity, ?_⟩
  intro n v t hv hvM ht hWidth w
  let s := 1-t
  let J (a : ℕ) := growingDensityScaledBetaMoment n a t
  let D := J 0+v*J 1/w
  let A := 1/s-(1+v)
  let N := 1+v/w
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₂ : 2 ≤ w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw' : 0 < w-1 := by linarith
  have hsδ : δ ≤ s := by dsimp [s]; linarith [ht.2]
  have hs : 0 < s := hδ.trans_le hsδ
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2.trans (by linarith)
  have hJ (a : ℕ) : 0 ≤ J a := growingDensityScaledBetaMoment_nonneg n a t
  have hJBound (a : ℕ) : J a ≤ 2*(a.factorial:ℝ)/δ^(a+1) :=
    growingDensityScaledBetaMoment_le hδ n hWidth ht a
  have hJ₀ : J 0 ≤ B := (hJBound 0).trans (by
    norm_num; dsimp [B]; linarith [show 0 ≤ 2/δ^2 by positivity, show 0 ≤ 4/δ^3 by positivity])
  have hJ₁ : J 1 ≤ B := (hJBound 1).trans (by
    norm_num [Nat.factorial]; dsimp [B]; linarith [show 0 ≤ 2/δ by positivity, show 0 ≤ 4/δ^3 by positivity])
  have hJ₂ : J 2 ≤ B := (hJBound 2).trans (by
    norm_num [Nat.factorial]; dsimp [B]; linarith [show 0 ≤ 2/δ by positivity, show 0 ≤ 2/δ^2 by positivity])
  have hD : D = growingDensityPinBetaMoment n 0 t+v*growingDensityPinBetaMoment n 1 t := by
    dsimp only [D, J]
    rw [growingDensityScaledBetaMoment_zero, growingDensityScaledBetaMoment, pow_one]
    change growingDensityPinBetaMoment n 0 t+v*(w*growingDensityPinBetaMoment n 1 t)/w = _
    field_simp [hw.ne']
  have hDmin : 1/2 ≤ D := by
    rw [hD]
    have h := growingDensityPinBeta_normalizer_lower n hv ht₀
    change 1+v/w ≤ _ at h
    have hV := (le_div_iff₀ hw).mpr (show -(1:ℝ)/2*w ≤ v by linarith)
    linarith only [h, hV]
  have hDpos : 0 < D := by linarith
  have hRec₀ : (s-1/w)*J 0 = 1-1/w-t*J 1/w := growingDensityScaledBetaMoment_zero_recurrence n t
  have hRec₁ : s*J 1 = J 0-t*J 2/w := by
    simpa only [Nat.cast_zero, zero_div, add_zero, zero_add, one_mul] using
      growingDensityScaledBetaMoment_succ_recurrence n 0 t
  let E := -t*J 2/s+w*(1+v)*(J 1-J 0)/(w-1)+v*J 2-v*J 1*A
  have hExact : N/D-(s+(t^2/s-t*v)/w)=t*E/(D*w^2) := by
    have hTilt : 1-J 0 = -t*(w*J 0-J 1)/(w-1) := by
      field_simp [hw.ne'] at hRec₀
      field_simp [hw'.ne']
      dsimp only [s] at hRec₀
      linear_combination -hRec₀
    have hNumerator : w*(N-s*D)=(1+v)*(1-J 0)+t*J 1+v*t*J 2/w := by
      dsimp only [N, D]
      field_simp [hw.ne'] at hRec₀ hRec₁ ⊢
      linear_combination -w*hRec₀-v*hRec₁
    have hA : t^2/s-t*v = t*A := by
      dsimp only [A, s]
      have : 1-t ≠ 0 := hs.ne'
      field_simp [this]
      ring
    let L := J 1-(1+v)*J 0+(1+v)*(J 1-J 0)/(w-1)+v*J 2/w
    have hN : w*(N-s*D) = t*L := by
      rw [hNumerator, hTilt]
      dsimp only [L]
      field_simp [hw.ne', hw'.ne']
      ring
    have hJDiff : J 1-J 0/s = -t*J 2/(w*s) := by
      field_simp [hw.ne',hs.ne'] at hRec₁ ⊢
      linear_combination hRec₁
    have hEL : L-D*A=E/w := by
      dsimp only [L,D]
      calc
        _ = (J 1-J 0/s)+(1+v)*(J 1-J 0)/(w-1)+v*J 2/w-v*J 1*A/w := by
          dsimp only [A]
          ring
        _ = _ := by
          rw [hJDiff]
          dsimp only [E]
          field_simp [hw.ne',hw'.ne',hs.ne']
    rw [hA]
    calc
      _ = (w*(N-s*D)-t*D*A)/(D*w) := by field_simp [hw.ne',hDpos.ne']; ring
      _ = (t*(L-D*A))/(D*w) := by rw [hN]; ring
      _ = _ := by rw [hEL]; ring
  have hAbsLin : |1+v| ≤ 1+M := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hAbsA : |A| ≤ 1/δ+1+M := by
    dsimp only [A]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (one_div_pos.mpr hs)]
    have hInv := one_div_le_one_div_of_le hδ hsδ
    linarith
  have hE : |E| ≤ K := by
    have hRatio : w/(w-1) ≤ 2 := (div_le_iff₀ hw').mpr (by linarith)
    have hDiff : |J 1-J 0| ≤ 2*B := by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hJ 1),abs_of_nonneg (hJ 0)]; linarith)
    have hA₁ : |-t*J 2/s| ≤ B/δ := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg ht₀, abs_of_nonneg (hJ 2), abs_of_pos hs]
      exact div_le_div₀ hB.le ((mul_le_of_le_one_left (hJ 2) ht₁).trans hJ₂) hδ hsδ
    have hA₂ : |w*(1+v)*(J 1-J 0)/(w-1)| ≤ 4*(1+M)*B := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hw',
        show w * |1+v| * |J 1-J 0| / (w-1) = (w/(w-1)) * |1+v| * |J 1-J 0| by ring]
      calc
        _ ≤ 2*(1+M)*(2*B) := by gcongr
        _ = _ := by ring
    have hA₃ : |v*J 2| ≤ M*B := by
      rw [abs_mul, abs_of_nonneg (hJ 2)]
      exact mul_le_mul hvM hJ₂ (hJ 2) hM
    have hA₄ : |v*J 1*A| ≤ M*B*(1/δ+1+M) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hJ 1)]
      exact mul_le_mul (mul_le_mul hvM hJ₁ (hJ 1) hM) hAbsA (abs_nonneg _) (by positivity)
    unfold E K
    calc
      _ ≤ |-t*J 2/s+w*(1+v)*(J 1-J 0)/(w-1)+v*J 2| + |v*J 1*A| := abs_sub _ _
      _ ≤ (|-t*J 2/s+w*(1+v)*(J 1-J 0)/(w-1)| + |v*J 2|) + |v*J 1*A| := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        exact add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hA₁ hA₂)) hA₃) hA₄
  rw [← hD]
  change |N/D-(s+(t^2/s-t*v)/w)| ≤ _
  rw [hExact, abs_div, abs_mul, abs_of_nonneg ht₀, abs_of_pos (by positivity : 0<D*w^2)]
  calc
    _ ≤ (t*K)/((1/2)*w^2) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hE ht₀) (by positivity)
      (mul_le_mul_of_nonneg_right hDmin (by positivity))
    _ = _ := by ring

end NHBandPoisson
