module

public import NHBandPoisson.CriticalRingWindowMassIncrements
public import NHBandPoisson.RingDiscreteMassMeanIncrementEnergy
public import NHBandPoisson.RingDiscreteFourierBand
public import Mathlib.Data.Nat.Log

/-! Finite physical mass spectra obey uniform sub-half-order
weighted bounds, from the grid increment estimates and signed bands. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem sum_ringSignedMassPower_band_le {L R : ℕ} (hL : 4 ≤ L) (hR : 0 < R)
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) {C : ℝ} (hC : 0 ≤ C)
    (hInc : ∀ a : Fin L, (∑ j ∈ ringSignedFrequencies L,
      (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j) ≤ C*blockCoordinate a)
    (s : Finset ℤ) (hs : ∀ j ∈ s, j ∈ ringSignedFrequencies L ∧ R ≤ j.natAbs ∧ j.natAbs ≤ 2*R) :
    (∑ j ∈ s, w j) ≤ 2*C/(R:ℝ) := by
  let : NeZero L := ⟨by omega⟩
  have hRp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  by_cases he : s = ∅
  · rw [he,Finset.sum_empty]
    positivity
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hLR : 2*R ≤ L := (Nat.mul_le_mul_left 2 (hs j hj).2.1).trans
    (two_mul_natAbs_le_of_mem_ringSignedFrequencies (hs j hj).1)
  obtain ⟨a,ha,hBand⟩ := exists_blockCoordinate_fourier_band hL hR hLR
  let G (j : ℤ) := (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j
  have hG (j : ℤ) : 0 ≤ G j :=
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hw j)
  have hBound (j : ℤ) (hj : j ∈ s) : w j ≤ 4*G j := by
    obtain ⟨hSigned,hLo,hHi⟩ := hs j hj
    have hB := hBand j hSigned hLo hHi
    have hCos : 1/4 ≤ 1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a) :=
      one_quarter_le_one_sub_cos_of_frequencyBand
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB.1 hB.2
    calc
      w j = 4*((1/4:ℝ)*w j) := by ring
      _ ≤ 4*G j := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCos (hw j)) (by norm_num)
  calc
    _ ≤ 4*(∑ j ∈ s, G j) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hBound
    _ ≤ 4*(∑ j ∈ ringSignedFrequencies L, G j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ (hs j hj).1) (fun j _ _ ↦ hG j)) (by norm_num)
    _ ≤ 4*(C*blockCoordinate a) := mul_le_mul_of_nonneg_left (hInc a) (by norm_num)
    _ ≤ 4*(C*(2*(R:ℝ))⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha hC) (by norm_num)
    _ = _ := by field_simp [hRp.ne']; ring

theorem tsum_ringSignedMassPower_rpow_le_of_grid_increment {L : ℕ} (hL : 4 ≤ L)
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hSupp : ∀ j ∉ ringSignedFrequencies L, w j = 0) {C : ℝ} (hC : 0 ≤ C)
    (hInc : ∀ a : Fin L, (∑ j ∈ ringSignedFrequencies L,
      (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j) ≤ C*blockCoordinate a)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (∑' j : ℤ, |(j:ℝ)|^p*w j) ≤ (2*C*(2:ℝ)^p)/(1-(2:ℝ)^p/2) := by
  let F (j : ℤ) := |(j:ℝ)|^p*w j
  let H (m : ℕ) := (2*C*(2:ℝ)^p)*(((2:ℝ)^p/2)^m)
  let mOf (j : ℤ) := Nat.log 2 j.natAbs
  have hRatio : (2:ℝ)^p/2 < 1 := by
    apply (div_lt_one (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ)) hp'
  have hH : Summable H := (summable_geometric_of_lt_one (by positivity) hRatio).mul_left _
  have hH₀ (m : ℕ) : 0 ≤ H m := by dsimp [H]; positivity
  have hAbs (j : ℤ) : |(j:ℝ)| = (j.natAbs:ℝ) := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm
  have hShell (m : ℕ) (s : Finset ℤ)
      (hs : ∀ j ∈ s, j ∈ ringSignedFrequencies L ∧ j ≠ 0 ∧ mOf j = m) :
      (∑ j ∈ s, F j) ≤ H m := by
    let R := 2^m
    have hR : 0 < R := by dsimp [R]; positivity
    have he (j : ℤ) (hj : j ∈ s) : j ∈ ringSignedFrequencies L ∧ R ≤ j.natAbs ∧ j.natAbs ≤ 2*R := by
      obtain ⟨hSigned,hj₀,hm⟩ := hs j hj
      have h₁ := Nat.pow_log_le_self 2 (mt Int.natAbs_eq_zero.mp hj₀)
      have h₂ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j.natAbs).le
      change Nat.log 2 j.natAbs = m at hm
      rw [hm] at h₁ h₂
      exact ⟨hSigned,h₁,by simpa only [R,pow_succ,mul_comm] using h₂⟩
    have hMass := sum_ringSignedMassPower_band_le hL hR hw hC hInc s he
    calc
      _ ≤ (2*(R:ℝ))^p * ∑ j ∈ s, w j := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        unfold F
        rw [hAbs]
        have hb : (j.natAbs:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast (he j hj).2.2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hb hp.le) (hw j)
      _ ≤ (2*(R:ℝ))^p*(2*C/(R:ℝ)) :=
        mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg (by positivity) _)
      _ = H m := by
        unfold H R
        simp only [Nat.cast_pow,Nat.cast_ofNat]
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (m:ℝ),
          Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_pow]
        ring
  let s := (ringSignedFrequencies L).erase 0
  have hZero (j : ℤ) (hj : j ∉ s) : F j = 0 := by
    by_cases hz : j=0
    · simp [F,hz,Real.zero_rpow hp.ne']
    have he : j ∉ ringSignedFrequencies L := fun h ↦ hj (Finset.mem_erase.mpr ⟨hz,h⟩)
    simp [F,hSupp j he]
  change (∑' j, F j) ≤ _
  rw [tsum_eq_sum hZero,← Finset.sum_fiberwise_of_maps_to
    (fun j hj ↦ Finset.mem_image_of_mem mOf hj) F]
  have hBound : (∑ m ∈ s.image mOf, H m) ≤ ∑' m, H m :=
    hH.sum_le_tsum _ (fun m _ ↦ hH₀ m)
  refine ((Finset.sum_le_sum (fun m _ ↦ hShell m _ ?_)).trans hBound).trans_eq ?_
  · intro j hj
    obtain ⟨hj,hm⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj₀,hj₁⟩ := Finset.mem_erase.mp hj
    exact ⟨hj₁,hj₀,hm⟩
  · unfold H
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) hRatio]
    rfl

theorem exists_eventually_ringWindowExpectedSignedMassPower_rpow_le
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      (∑' j : ℤ, |(j:ℝ)|^p*ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j) ≤ M := by
  obtain ⟨C,hC,h⟩ := exists_eventually_integral_abs_physicalRingMassIncrement_pow_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount 2 (by decide)
  have hRatio' : (2:ℝ)^p/2 < 1 := by
    apply (div_lt_one (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ)) hp'
  let M := (2*(C/2)*(2:ℝ)^p)/(1-(2:ℝ)^p/2)
  refine ⟨M,by dsimp [M]; positivity [sub_pos.mpr hRatio'],?_⟩
  filter_upwards [h] with n hn left
  let L := k n+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let w := ringWindowExpectedSignedMassPower (m n+2) L left (U n)
  have hw (j : ℤ) : 0 ≤ w j := integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j
  have hSupp (j : ℤ) (hj : j ∉ ringSignedFrequencies L) : w j = 0 := by
    simp [w,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]
  apply tsum_ringSignedMassPower_rpow_le_of_grid_increment (hk n) hw hSupp (by positivity : 0 ≤ C/2) _ hp hp'
  intro a
  rw [sum_ringWindowExpectedSignedMassPower_one_sub_cos_eq_incrementSq left (hU n)]
  have hD : dist (quadraticRingSiteTime a) (quadraticRingSiteTime (0:Fin L)) = blockCoordinate a := by
    change |blockCoordinate a-blockCoordinate (0:Fin L)| = blockCoordinate a
    rw [show blockCoordinate (0:Fin L) = 0 by simp [blockCoordinate],sub_zero,
      abs_of_nonneg (by unfold blockCoordinate; positivity)]
  have hInc := hn a 0 left
  dsimp only at hInc
  rw [hD,Real.sq_sqrt (by unfold blockCoordinate; positivity)] at hInc
  simp only [sq_abs] at hInc
  exact (mul_le_mul_of_nonneg_left hInc (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq (by ring)

end NHBandPoisson
