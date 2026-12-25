module

public import NHBandPoisson.GrowingDensityBetaQuotient

/-! Uniform bulk estimates for the two coefficients in the marginal score. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem exists_growingDensityBetaScoreWeights_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (k : ℕ) (v t : ℝ), -1 ≤ v → |v| ≤ M → t ∈ Icc 0 (1-δ) →
      2 ≤ δ*((k:ℝ)+2) →
      let w := (k:ℝ)+2
      let I (a : ℕ) := growingDensityPinBetaMoment k a t
      let Z := I 0+v*I 1
      |(1+v)*I 1/Z| ≤ C/w ∧ |w*(I 1+v*I 2)/Z-1/(1-t)| ≤ C/w := by
  let B := 2/δ^2+4/δ^3
  let C := 2*B*((1+M)+(M+(1+M)/δ))
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro k v t hv hvM ht hWidth w I Z
  let J (a : ℕ) := growingDensityScaledBetaMoment k a t
  let s := 1-t
  have hw₂ : 2 ≤ w := by unfold w; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hw : 0 < w := by linarith
  have hsδ : δ ≤ s := by unfold s; linarith [ht.2]
  have hs : 0 < s := hδ.trans_le hsδ
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2.trans (by linarith)
  have hJ (a : ℕ) : 0 ≤ J a := growingDensityScaledBetaMoment_nonneg k a t
  have hJ₁ : J 1 ≤ B := (growingDensityScaledBetaMoment_le hδ k hWidth ht 1).trans (by
    norm_num [B, Nat.factorial]
    positivity)
  have hJ₂ : J 2 ≤ B := (growingDensityScaledBetaMoment_le hδ k hWidth ht 2).trans (by
    norm_num [B, Nat.factorial]
    linarith [show 0 ≤ 2/δ^2 by positivity])
  have hZmin : 1/2 ≤ Z := by
    have h := growingDensityPinBeta_normalizer_lower k hv ht.1
    change 1+v/w ≤ Z at h
    have hV := (le_div_iff₀ hw).mpr (show -(1:ℝ)/2*w ≤ v by linarith)
    linarith only [h,hV]
  have hZ : 0 < Z := by linarith
  have hZeq : Z=J 0+v*J 1/w := by
    unfold Z J
    rw [growingDensityScaledBetaMoment_zero, growingDensityScaledBetaMoment, pow_one]
    change I 0+v*I 1 = I 0+v*(w*I 1)/w
    field_simp [hw.ne']
  have hi1 : I 1=J 1/w := by
    unfold J growingDensityScaledBetaMoment
    rw [pow_one]
    exact (mul_div_cancel_left₀ _ hw.ne').symm
  have hi2 : I 2=J 2/w^2 := by
    unfold J growingDensityScaledBetaMoment
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hw.ne')).symm
  have hZinv : 1/Z ≤ 2 := (div_le_iff₀ hZ).mpr (by linarith)
  have hv' : 0 ≤ 1+v := by linarith
  have hv₁ : 1+v ≤ 1+M := by linarith [le_abs_self v]
  have hRec : s*J 1 = J 0-t*J 2/w := by
    simpa only [Nat.cast_zero, zero_div, add_zero, zero_add, one_mul] using
      growingDensityScaledBetaMoment_succ_recurrence k 0 t
  constructor
  · rw [hi1, abs_of_nonneg (by positivity [hJ 1])]
    calc
      _ = ((1+v)*J 1*(1/Z))/w := by ring
      _ ≤ ((1+M)*B*2)/w := by
        apply div_le_div_of_nonneg_right _ hw.le
        exact mul_le_mul (mul_le_mul hv₁ hJ₁ (hJ 1) (by positivity)) hZinv (by positivity) (by positivity)
      _ ≤ C/w := by
        apply div_le_div_of_nonneg_right _ hw.le
        unfold C
        nlinarith [mul_nonneg hB.le (show 0 ≤ M+(1+M)/δ by positivity)]
  · have hExact : w*(I 1+v*I 2)/Z-1/s =
        ((v*J 2-(t*J 2+v*J 1)/s)/Z)/w := by
      rw [hi1,hi2]
      have hRec' : J 0=s*J 1+t*J 2/w := by linarith only [hRec]
      field_simp [hw.ne',hs.ne',hZ.ne']
      rw [hZeq,hRec']
      field_simp [hw.ne']
      ring
    rw [hExact,abs_div,abs_div,abs_of_pos hw,abs_of_pos hZ]
    have hV₂ : |v*J 2| ≤ M*B := by
      rw [abs_mul,abs_of_nonneg (hJ 2)]
      exact mul_le_mul hvM hJ₂ (hJ 2) hM
    have hT₂ : |t*J 2| ≤ B := by
      rw [abs_of_nonneg (mul_nonneg ht₀ (hJ 2))]
      exact (mul_le_of_le_one_left (hJ 2) ht₁).trans hJ₂
    have hV₁ : |v*J 1| ≤ M*B := by
      rw [abs_mul,abs_of_nonneg (hJ 1)]
      exact mul_le_mul hvM hJ₁ (hJ 1) hM
    have hNum : |v*J 2-(t*J 2+v*J 1)/s| ≤ B*(M+(1+M)/δ) := by
      have hSecond : |(t*J 2+v*J 1)/s| ≤ (B+M*B)/δ := by
        rw [abs_div,abs_of_pos hs]
        have hN := (abs_add_le (t*J 2) (v*J 1)).trans (add_le_add hT₂ hV₁)
        exact div_le_div₀ (by positivity) hN hδ hsδ
      exact ((abs_sub _ _).trans (add_le_add hV₂ hSecond)).trans_eq (by ring)
    calc
      _ = (|v*J 2-(t*J 2+v*J 1)/s| * (1/Z))/w := by ring
      _ ≤ (B*(M+(1+M)/δ)*2)/w := by
        apply div_le_div_of_nonneg_right _ hw.le
        exact mul_le_mul hNum hZinv (by positivity) (by positivity)
      _ ≤ C/w := by
        apply div_le_div_of_nonneg_right _ hw.le
        unfold C
        nlinarith [mul_nonneg hB.le (show 0 ≤ 1+M by positivity)]

end NHBandPoisson
