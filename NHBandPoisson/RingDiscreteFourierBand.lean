module

public import NHBandPoisson.RingSignedMassSpectrum

/-! On each ring, an appropriate grid lag detects an entire frequency
band, even when the frequencies are close to the Nyquist frequency. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

theorem two_mul_natAbs_le_of_mem_ringSignedFrequencies {L : ℕ} [NeZero L]
    {j : ℤ} (hj : j ∈ ringSignedFrequencies L) : 2*j.natAbs ≤ L := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  have hLo := Int.le_bmod (x := (b.val:ℤ)) (NeZero.pos L)
  have hHi := Int.bmod_lt (x := (b.val:ℤ)) (NeZero.pos L)
  omega

private theorem abs_intCast_eq_natAbs (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by
  rw [← Int.cast_abs]
  simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm

theorem exists_blockCoordinate_fourier_band {L R : ℕ} (hL : 4 ≤ L) (hR : 0 < R) (hLR : 2*R ≤ L) :
    ∃ a : Fin L, blockCoordinate a ≤ (2*(R:ℝ))⁻¹ ∧
      ∀ j ∈ ringSignedFrequencies L, R ≤ j.natAbs → j.natAbs ≤ 2*R →
        1/8 ≤ |(j:ℝ)| *blockCoordinate a ∧ |(j:ℝ)| *blockCoordinate a ≤ 1/2 := by
  let : NeZero L := ⟨by omega⟩
  have hLp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hRp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hLRr : 2*(R:ℝ) ≤ L := by exact_mod_cast hLR
  by_cases h : 4*R ≤ L
  · let n := L/(4*R)
    have hn : 0 < n := Nat.div_pos h (by omega)
    have hLt : n < L := by
      dsimp [n]
      exact Nat.div_lt_self (by omega) (by omega)
    let a : Fin L := ⟨n,hLt⟩
    have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hMulNat : n*(4*R) ≤ L := Nat.div_mul_le_self L (4*R)
    have hMulLe : (n:ℝ)*(4*(R:ℝ)) ≤ L := by exact_mod_cast hMulNat
    have hMulLt : (L:ℝ) < ((n:ℝ)+1)*(4*(R:ℝ)) := by
      have hx := Nat.mod_lt L (by omega : 0 < 4*R)
      have he : (4*R)*n+L%(4*R) = L := Nat.div_add_mod L (4*R)
      have hNat : L < (n+1)*(4*R) := by
        rw [Nat.add_mul, Nat.one_mul, mul_comm n]
        omega
      exact_mod_cast hNat
    refine ⟨a,?_⟩
    change (n:ℝ)/(L:ℝ) ≤ (2*(R:ℝ))⁻¹ ∧ _
    constructor
    · rw [← one_div,div_le_div_iff₀ hLp (by positivity),one_mul]
      nlinarith only [hMulLe,mul_nonneg hRp.le (Nat.cast_nonneg (α := ℝ) n)]
    intro j hj hjl hjh
    have hjl' : (R:ℝ) ≤ (j.natAbs:ℝ) := by exact_mod_cast hjl
    have hjh' : (j.natAbs:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hjh
    rw [abs_intCast_eq_natAbs]
    change 1/8 ≤ (j.natAbs:ℝ)*((n:ℝ)/(L:ℝ)) ∧
      (j.natAbs:ℝ)*((n:ℝ)/(L:ℝ)) ≤ 1/2
    rw [← mul_div_assoc, le_div_iff₀ hLp,div_le_iff₀ hLp]
    constructor
    · have he := mul_le_mul_of_nonneg_right hjl' (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [he,hMulLt,mul_le_mul_of_nonneg_left hN hRp.le]
    · have he := mul_le_mul_of_nonneg_right hjh' (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [he,hMulLe]
  · let a : Fin L := ⟨1,by omega⟩
    have ha : blockCoordinate a = (1:ℝ)/(L:ℝ) := by simp [blockCoordinate,a]
    refine ⟨a,?_⟩
    rw [ha]
    constructor
    · rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) hLRr
    intro j hj hjl _
    rw [abs_intCast_eq_natAbs]
    rw [mul_one_div,le_div_iff₀ hLp,div_le_iff₀ hLp]
    have he : (L:ℝ) < 4*(R:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hjl' : (R:ℝ) ≤ (j.natAbs:ℝ) := by exact_mod_cast hjl
    have hjh : 2*(j.natAbs:ℝ) ≤ L := by
      exact_mod_cast two_mul_natAbs_le_of_mem_ringSignedFrequencies hj
    constructor <;> linarith only [he,hjl',hjh,hLp]

theorem one_quarter_le_one_sub_cos_of_frequencyBand {j : ℤ} {t : ℝ} (ht : 0 ≤ t)
    (h₁ : 1/8 ≤ |(j:ℝ)| *t) (h₂ : |(j:ℝ)| *t ≤ 1/2) :
    1/4 ≤ 1-Real.cos (2*Real.pi*(j:ℝ)*t) := by
  let x := 2*Real.pi*(j:ℝ)*t
  have hx : |x| = 2*Real.pi*(|(j:ℝ)| *t) := by
    dsimp [x]
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_pos Real.pi_pos,abs_of_nonneg ht]
    ring
  have hLo : Real.pi/4 ≤ |x| := by
    rw [hx]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
  have hHi : |x| ≤ Real.pi := by
    rw [hx]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]
  have hCos : Real.cos x = Real.cos |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  change 1/4 ≤ 1-Real.cos x
  rw [hCos]
  have hh := Real.antitoneOn_cos (show Real.pi/4 ∈ Icc 0 Real.pi by
    exact ⟨by positivity,by linarith [Real.pi_pos]⟩) ⟨abs_nonneg _,hHi⟩ hLo
  rw [Real.cos_pi_div_four] at hh
  have hSqrt : Real.sqrt 2 ≤ 3/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [hh,hSqrt]

end NHBandPoisson
