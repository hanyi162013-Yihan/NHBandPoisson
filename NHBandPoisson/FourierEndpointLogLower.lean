module

public import NHBandPoisson.DyadicCosineSum
public import NHBandPoisson.FourierEndpointLogBound

/-! A lower linear covariance drop on the nonzero half-grid forces
a logarithmic lower bound for total absolute-frequency-weighted energy. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem dyadic_floor_gridCoordinate {L m : ℕ} (hL : 4 ≤ L)
    (hm : 1 ≤ m) (hm' : m ≤ Nat.log 2 L) :
    ∃ a : Fin L, a.val = L/2^m ∧ 0 < a.val ∧
      ((2:ℝ)^m)⁻¹/2 ≤ blockCoordinate a ∧
      blockCoordinate a ≤ ((2:ℝ)^m)⁻¹ ∧ blockCoordinate a ≤ 1/2 := by
  let d := 2^m
  let n := L/d
  have hd : 2 ≤ d := by
    dsimp [d]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm : (2:ℕ)^1 ≤ 2^m)
  have hdL : d ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2) hm').trans
    (Nat.pow_log_le_self 2 (by omega : L ≠ 0))
  have hn : 0 < n := Nat.div_pos hdL (by omega)
  let a : Fin L := ⟨n,Nat.div_lt_self (by omega) (by omega)⟩
  have hR : (d:ℝ) = (2:ℝ)^m := by simp [d]
  have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hMul : (n:ℝ)*d ≤ L := by exact_mod_cast Nat.div_mul_le_self L d
  have hLt : (L:ℝ) < ((n:ℝ)+1)*d := by
    have h₁ := Nat.mod_lt L (by omega : 0 < d)
    have h₂ : d*n+L%d = L := Nat.div_add_mod L d
    have h₃ : L < (n+1)*d := by rw [Nat.add_mul,Nat.one_mul,mul_comm n]; omega
    exact_mod_cast h₃
  refine ⟨a,rfl,hn,?_⟩
  change ((2:ℝ)^m)⁻¹/2 ≤ (n:ℝ)/L ∧
    (n:ℝ)/L ≤ ((2:ℝ)^m)⁻¹ ∧ (n:ℝ)/L ≤ 1/2
  rw [← hR]
  have hUp : (n:ℝ)/L ≤ (d:ℝ)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hLp hD,one_mul]
    exact hMul
  refine ⟨?_,hUp,hUp.trans ?_⟩
  · rw [← one_div,div_div,div_le_div_iff₀ (by positivity) hLp,one_mul]
    nlinarith only [hLt,mul_le_mul_of_nonneg_right hN hD.le]
  · simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hD₂

theorem tsum_ringSignedMassPower_frequency_ge_log_of_grid_increment {L : ℕ} (hL : 4 ≤ L)
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hSupp : ∀ j ∉ ringSignedFrequencies L, w j = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hInc : ∀ a : Fin L, 0 < a.val → blockCoordinate a ≤ 1/2 →
      C*blockCoordinate a ≤ ∑ j ∈ ringSignedFrequencies L, cosineFrequencyDrop j (blockCoordinate a)*w j) :
    C/(16*(1+Real.pi^2)*Real.log 2)*Real.log (L:ℝ) ≤ (∑' j : ℤ, |(j:ℝ)| * w j) := by
  let M := Nat.log 2 L
  let s := Finset.Icc 1 M
  let v := ringSignedFrequencies L
  let t (m : ℕ) := ((L/2^m:ℕ):ℝ)/(L:ℝ)
  let F (m : ℕ) := ∑ j ∈ v, cosineFrequencyDrop j (t m)*w j
  have hT (m : ℕ) (hm : m ∈ s) :
      ((2:ℝ)^m)⁻¹/2 ≤ t m ∧ t m ≤ ((2:ℝ)^m)⁻¹ ∧ C*t m ≤ F m := by
    obtain ⟨a,ha,ha₀,ha₁,ha₂,ha₃⟩ := dyadic_floor_gridCoordinate hL
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    have ht : blockCoordinate a = t m := by unfold blockCoordinate t; rw [ha]
    refine ⟨ht ▸ ha₁,ht ▸ ha₂,?_⟩
    unfold F
    rw [← ht]
    exact hInc a ha₀ ha₃
  have hSumLower : (M:ℝ)*(C/2) ≤ ∑ m ∈ s, (2:ℝ)^m*F m := by
    have hCard : s.card = M := by simp [s]
    rw [← hCard,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨h₁,_,h₃⟩ := hT m hm
    calc
      _ = (2:ℝ)^m*(C*(((2:ℝ)^m)⁻¹/2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left h₁ hC).trans h₃) (by positivity)
  have hSumUpper : (∑ m ∈ s, (2:ℝ)^m*F m) ≤
      4*(1+Real.pi^2)*(∑ j ∈ v, |(j:ℝ)| * w j) := by
    simp only [F,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (sum_dyadic_cosineFrequencyDrop_le j s t fun m hm ↦
        ⟨by unfold t; positivity,(hT m hm).2.1⟩) (hw j)
  have hM : 1 ≤ M := (by decide : 1 ≤ Nat.log 2 4).trans (Nat.log_mono_right hL)
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog : Real.log (L:ℝ) ≤ 2*(M:ℝ)*Real.log 2 := by
    have h₁ : (L:ℝ) ≤ (2:ℝ)^(M+1) := by
      dsimp [M]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    have h₂ : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h₁
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [h₂]) hLog₂.le)
  rw [tsum_eq_sum (s := v) (fun j hj ↦ by rw [hSupp j hj,mul_zero])]
  have h := hSumLower.trans hSumUpper
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hLog hC,
    mul_le_mul_of_nonneg_right h (show 0 ≤ 4*Real.log 2 by positivity)]

end NHBandPoisson
