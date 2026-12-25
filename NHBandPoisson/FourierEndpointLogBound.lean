module

public import NHBandPoisson.CriticalRingWeightedFourierConvergence

/-! At the endpoint, each dyadic band of positive frequency
energy contributes at most a fixed constant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace NHBandPoisson

theorem sum_frequencyEnergy_le_log_of_band_bounds {L : ℕ}
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) {C : ℝ}
    (s : Finset ℤ) (hL : ∀ j ∈ s, j.natAbs ≤ L)
    (hBands : ∀ m : ℕ, ∀ t ⊆ s, (∀ j ∈ t, j ≠ 0 ∧ Nat.log 2 j.natAbs = m) →
      (∑ j ∈ t, w j) ≤ C/((2:ℝ)^m)) :
    (∑ j ∈ s, |(j:ℝ)| * w j) ≤ (2*C)*((Nat.log 2 L:ℕ):ℝ)+(2*C) := by
  let F (j : ℤ) := |(j:ℝ)| * w j
  let s₀ := s.erase 0
  let mOf (j : ℤ) := Nat.log 2 j.natAbs
  have hZero : F 0 = 0 := by simp [F]
  have hS : (∑ j ∈ s, F j) = ∑ j ∈ s₀, F j := by
    by_cases hz : (0:ℤ) ∈ s
    · rw [← Finset.sum_erase_add _ F hz,hZero,add_zero]
    · simp [s₀,hz]
  have hAll (j : ℤ) (hj : j ∈ s₀) : mOf j ∈ Finset.range (Nat.log 2 L+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hL j (Finset.mem_of_mem_erase hj))))
  change (∑ j ∈ s, F j) ≤ _
  rw [hS,← Finset.sum_fiberwise_of_maps_to hAll F]
  calc
    _ ≤ ∑ _ ∈ Finset.range (Nat.log 2 L+1), 2*C := by
      apply Finset.sum_le_sum
      intro m hm
      let t := s₀.filter (fun j ↦ mOf j = m)
      let r := (2:ℝ)^m
      have hr : 0 < r := by dsimp [r]; positivity
      have hBy (j : ℤ) (hj : j ∈ t) : j ≠ 0 ∧ Nat.log 2 j.natAbs = m :=
        ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩
      have hB := hBands m t
        (fun _ hj ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1) hBy
      change (∑ j ∈ t, F j) ≤ 2*C
      calc
        _ ≤ 2*r*(∑ j ∈ t, w j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j hj
          have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j.natAbs).le
          rw [(hBy j hj).2] at h
          have hR : (j.natAbs:ℝ) ≤ 2*r := by
            rw [show 2*r = (2:ℝ)^(m+1) by dsimp [r]; rw [pow_succ,mul_comm]]
            exact_mod_cast h
          have hAbs : |(j:ℝ)| = (j.natAbs:ℝ) := by
            rw [← Int.cast_abs]
            simpa only [Int.cast_natCast] using
              (congrArg (fun z : ℤ ↦ (z:ℝ)) (Int.natCast_natAbs j)).symm
          unfold F
          rw [hAbs]
          exact mul_le_mul_of_nonneg_right hR (hw j)
        _ ≤ 2*r*(C/r) := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = _ := by field_simp [hr.ne']
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem tsum_ringSignedMassPower_frequency_le_log_of_grid_increment {L : ℕ} (hL : 4 ≤ L)
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hSupp : ∀ j ∉ ringSignedFrequencies L, w j = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hInc : ∀ a : Fin L, (∑ j ∈ ringSignedFrequencies L,
      (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j) ≤ C*blockCoordinate a) :
    (∑' j : ℤ, |(j:ℝ)| * w j) ≤ 4*C*(((Nat.log 2 L:ℕ):ℝ)+1) := by
  let : NeZero L := ⟨by omega⟩
  rw [tsum_eq_sum (s := ringSignedFrequencies L) (fun j hj ↦ by rw [hSupp j hj,mul_zero])]
  have hL' (j : ℤ) (hj : j ∈ ringSignedFrequencies L) : j.natAbs ≤ L :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (two_mul_natAbs_le_of_mem_ringSignedFrequencies hj)
  have hBand (m : ℕ) (t : Finset ℤ) (ht : t ⊆ ringSignedFrequencies L)
      (hJ : ∀ j ∈ t, j ≠ 0 ∧ Nat.log 2 j.natAbs = m) :
      (∑ j ∈ t, w j) ≤ 2*C/(2:ℝ)^m := by
    have h := sum_ringSignedMassPower_band_le (R := 2^m) hL (by positivity) hw hC hInc t ?_
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
    intro j hj
    have hm := (hJ j hj).2
    have h₁ := Nat.pow_log_le_self 2 (mt Int.natAbs_eq_zero.mp (hJ j hj).1)
    have h₂ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j.natAbs).le
    rw [hm] at h₁ h₂
    exact ⟨ht hj,h₁,by simpa only [pow_succ,mul_comm] using h₂⟩
  exact (sum_frequencyEnergy_le_log_of_band_bounds hw
    (ringSignedFrequencies L) hL' hBand).trans_eq (by ring)

theorem exists_eventually_ringWindowExpectedFourierFrequencyEnergy_le_log
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ left : Bool,
      ringWindowExpectedFourierFrequencyEnergy (m n+2) (k n+1) left (U n) ≤
        C*(Real.log ((k n+1:ℕ):ℝ)+1) := by
  obtain ⟨M,hM,h⟩ := exists_eventually_integral_abs_physicalRingMassIncrement_pow_le
    m k hk hK hWidth hA hB hRatio r hr hr' hRadius U hU hSub hCount 2 (by decide)
  let C := 2*M*(1+(Real.log 2)⁻¹)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [h] with n hn left
  let L := k n+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let w := ringWindowExpectedSignedMassPower (m n+2) L left (U n)
  have hw (j : ℤ) : 0 ≤ w j := integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j
  have hSupp (j : ℤ) (hj : j ∉ ringSignedFrequencies L) : w j = 0 := by
    simp [w,ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]
  have hInc (a : Fin L) : (∑ j ∈ ringSignedFrequencies L,
      (1-Real.cos (2*Real.pi*(j:ℝ)*blockCoordinate a))*w j) ≤ (M/2)*blockCoordinate a := by
    unfold w
    rw [sum_ringWindowExpectedSignedMassPower_one_sub_cos_eq_incrementSq left (hU n)]
    have hD : dist (quadraticRingSiteTime a) (quadraticRingSiteTime (0:Fin L)) = blockCoordinate a := by
      change |blockCoordinate a-blockCoordinate (0:Fin L)| = _
      rw [show blockCoordinate (0:Fin L) = 0 by simp [blockCoordinate],sub_zero,
        abs_of_nonneg (by unfold blockCoordinate; positivity)]
    have hi := hn a 0 left
    dsimp only at hi
    rw [hD,Real.sq_sqrt (by unfold blockCoordinate; positivity)] at hi
    simp only [sq_abs] at hi
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (1/2:ℝ))).trans_eq (by ring)
  have hBnd := tsum_ringSignedMassPower_frequency_le_log_of_grid_increment
    (hk n) hw hSupp (by positivity : 0 ≤ M/2) hInc
  have hN : 1 ≤ (L:ℝ) := by dsimp [L]; exact_mod_cast Nat.succ_pos (k n)
  have hLE : ((Nat.log 2 L:ℕ):ℝ) ≤ (Real.log (L:ℝ))/(Real.log 2) := by
    apply (le_div_iff₀ hLog).mpr
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 L))
      (by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne L) : (2:ℝ)^(Nat.log 2 L) ≤ (L:ℝ))
    rwa [Real.log_pow] at h
  change (∑' j : ℤ, |(j:ℝ)| * w j) ≤ C*(Real.log (L:ℝ)+1)
  refine hBnd.trans ?_
  unfold C
  rw [div_eq_mul_inv] at hLE
  have hh := mul_le_mul_of_nonneg_left hLE (by positivity : 0 ≤ 2*M)
  nlinarith only [hh,mul_nonneg (by positivity : 0 ≤ 2*M) (Real.log_nonneg hN),
    mul_nonneg (by positivity : 0 ≤ 2*M) (inv_nonneg.mpr hLog.le)]

theorem exists_calibratedOriginRingDisks_expectedFourierFrequencyEnergy_diverges_le_log
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio : ℝ} (hRatio₀ : 0 < ratio)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 3/(4*Real.exp 24)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n ∧ r n ≤ 2/Real.sqrt ((((m n+2)*(k n+1):ℕ):ℝ))) ∧
      (∀ᶠ n in atTop, 0 < r n ∧
        (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (ball 0 (r n)) = τ) ∧
      ∃ C > (0:ℝ), (∀ left : Bool,
        Tendsto (fun n ↦ ∫ p in ball 0 (r n) ×ˢ univ, ringSignedMassFrequencyEnergy (scaledPhysicalBlockMass p.2)
          ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left) atTop atTop) ∧
      (∀ᶠ n in atTop, ∀ left : Bool,
        (∫ p in ball 0 (r n) ×ˢ univ, ringSignedMassFrequencyEnergy (scaledPhysicalBlockMass p.2)
          ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left) ≤
          C*(Real.log ((k n+1:ℕ):ℝ)+1)) := by
  obtain ⟨r,hr,hCount,hDiv⟩ := exists_calibratedOriginRingDisks_expectedFourierFrequencyEnergy_atTop
    m k hk hK hWidth hRatio₀ hRatio hτ hτ'
  have hScale : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ h ↦ h.le
  have hW (n : ℕ) : 0 < m n+2 := by omega
  have hr₁ (n : ℕ) : r n ≤ 1 :=
    radius_le_one_of_le_two_div_sqrt_size ((hk n).trans (Nat.le_mul_of_pos_left _ (hW n))) (hr n).2
  have hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ 2 := by
    apply Eventually.of_forall
    intro n
    refine (length_mul_sq_le_of_le_two_div_sqrt_size (hW n) (Nat.succ_pos _) (hr n).1 (hr n).2).trans ?_
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (2:ℝ) ≤ ((m n+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ m n+2 by omega)
    linarith only [h]
  obtain ⟨C,hC,h⟩ := exists_eventually_ringWindowExpectedFourierFrequencyEnergy_le_log
    m k hk hK hWidth (by positivity : 0 < ratio+1) (by norm_num : (0:ℝ) ≤ 2)
    hScale r (fun n ↦ (hr n).1) hr₁ hRadius (fun n ↦ ball 0 (r n))
    (fun _ ↦ measurableSet_ball) (fun _ _ hz ↦ (mem_ball_zero_iff.mp hz).le)
    (hCount.mono fun _ hc ↦ hc.2.symm ▸ hτ)
  refine ⟨r,hr,hCount,τ*C,mul_pos hτ hC,hDiv,?_⟩
  filter_upwards [h,hCount] with n hn hc left
  rw [integral_ringSignedMassFrequencyEnergy_eq_mass_mul left measurableSet_ball,hc.2]
  exact (mul_le_mul_of_nonneg_left (hn left) hτ.le).trans_eq (by ring)

end NHBandPoisson
