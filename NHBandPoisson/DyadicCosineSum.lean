module

public import NHBandPoisson.CosineSpectrumMomentBounds
public import Mathlib.Algebra.Field.GeomSum

/-! A fixed frequency contributes a bounded multiple of its absolute
value to the inverse-lag-weighted sum of dyadic covariance drops. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem sum_dyadic_cosineFrequencyDrop_le (j : ℤ) (s : Finset ℕ) (t : ℕ → ℝ)
    (ht : ∀ m ∈ s, 0 ≤ t m ∧ t m ≤ ((2:ℝ)^m)⁻¹) :
    (∑ m ∈ s, (2:ℝ)^m*cosineFrequencyDrop j (t m)) ≤
      4*(1+Real.pi^2)*|(j:ℝ)| := by
  by_cases hj : j = 0
  · simp [hj,cosineFrequencyDrop]
  let R := (j.natAbs:ℝ)
  let M := Nat.log 2 j.natAbs
  let F (m : ℕ) := (2:ℝ)^m*cosineFrequencyDrop j (t m)
  let low := s.filter (· ≤ M)
  let high := s.filter (fun m ↦ ¬m ≤ M)
  have hR₁ : (2:ℝ)^M ≤ R := by
    dsimp [R,M]
    exact_mod_cast Nat.pow_log_le_self 2 (mt Int.natAbs_eq_zero.mp hj)
  have hR₂ : R ≤ 2*(2:ℝ)^M := by
    rw [mul_comm,← pow_succ]
    dsimp [R,M]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j.natAbs).le
  have hLow : (∑ m ∈ low, F m) ≤ 4*R := by
    calc
      _ ≤ ∑ m ∈ low, 2*(2:ℝ)^m := by
        apply Finset.sum_le_sum
        intro m _
        unfold F
        linarith only [mul_le_mul_of_nonneg_left (cosineFrequencyDrop_le_two j (t m))
          (by positivity : 0 ≤ (2:ℝ)^m)]
      _ ≤ ∑ m ∈ Finset.range (M+1), 2*(2:ℝ)^m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm).2)
        · intro m _ _
          positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
        norm_num
        linarith only [hR₁]
  have hGeom : (∑ m ∈ high, ((2:ℝ)^m)⁻¹) ≤ ((2:ℝ)^M)⁻¹ := by
    let u := high.image (fun m ↦ m-(M+1))
    have hm (m : ℕ) (hm : m ∈ high) : M+1 ≤ m := by
      have := (Finset.mem_filter.mp hm).2
      omega
    have hu : Set.InjOn (fun m : ℕ ↦ m-(M+1)) ↑high := by
      intro a ha b hb he
      have ha' := hm a ha
      have hb' := hm b hb
      change a-(M+1) = b-(M+1) at he
      omega
    have hS : (∑ m ∈ high, ((2:ℝ)^m)⁻¹) =
        ((2:ℝ)^(M+1))⁻¹*(∑ n ∈ u, (1/2:ℝ)^n) := by
      rw [Finset.mul_sum,Finset.sum_image hu]
      apply Finset.sum_congr rfl
      intro m hmem
      have he : M+1+(m-(M+1)) = m := by have := hm m hmem; omega
      calc
        ((2:ℝ)^m)⁻¹ = ((2:ℝ)^(M+1+(m-(M+1))))⁻¹ := by rw [he]
        _ = _ := by simp only [pow_add,mul_inv_rev,one_div,inv_pow]; ring
    have hSum := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).sum_le_tsum u (fun n _ ↦ by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at hSum
    norm_num at hSum
    rw [hS]
    refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hHigh : (∑ m ∈ high, F m) ≤ 4*Real.pi^2*R := by
    calc
      _ ≤ ∑ m ∈ high, (2*Real.pi^2*R^2)*((2:ℝ)^m)⁻¹ := by
        apply Finset.sum_le_sum
        intro m hm
        let a := (2:ℝ)^m
        have ha : 0 < a := by dsimp [a]; positivity
        obtain ⟨ht₀,ht'⟩ := ht m (Finset.mem_filter.mp hm).1
        have hSq : (t m)^2 ≤ (a⁻¹)^2 := pow_le_pow_left₀ ht₀ ht' 2
        have hJ : (j:ℝ)^2 = R^2 := by rw [← sq_abs,abs_intCast_real_eq_natAbs]
        have hC := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(j:ℝ)*t m)
        have hB : cosineFrequencyDrop j (t m) ≤ (2*Real.pi^2*R^2)*(t m)^2 := by
          unfold cosineFrequencyDrop
          rw [← hJ]
          nlinarith only [hC]
        change a*cosineFrequencyDrop j (t m) ≤ (2*Real.pi^2*R^2)*a⁻¹
        refine (mul_le_mul_of_nonneg_left (hB.trans
          (mul_le_mul_of_nonneg_left hSq (by positivity))) ha.le).trans_eq ?_
        field_simp [ha.ne']
      _ ≤ (2*Real.pi^2*R^2)*((2:ℝ)^M)⁻¹ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hR₂ (show 0 ≤ 2*Real.pi^2*R by positivity)
        rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
        nlinarith only [h]
  rw [abs_intCast_real_eq_natAbs]
  change (∑ m ∈ s, F m) ≤ 4*(1+Real.pi^2)*R
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ M)]
  change (∑ m ∈ low, F m)+(∑ m ∈ high, F m) ≤ _
  linarith only [hLow,hHigh]

end NHBandPoisson
