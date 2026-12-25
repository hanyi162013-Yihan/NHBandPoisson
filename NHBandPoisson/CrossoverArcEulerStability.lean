module

public import NHBandPoisson.CrossoverArcEulerTransfer
public import Mathlib.Analysis.ODE.DiscreteGronwall

/-! Local comparison errors accumulate with the exponential bound for
the discrete linear transfer. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem norm_crossoverArcEuler_error_le {A : Type*} [NormedRing A] [NormOneClass A]
    (U V L : ℕ→A) (a : ℕ→ℝ) (n : ℕ) {c : ℝ} (hc : 0≤c)
    (h₀ : U 0=V 0) (hL : ∀ j<n, ‖L j‖≤c)
    (hU : ∀ j<n, U (j+1)=(1+L j)*U j) (ha : ∀ j<n, 0≤a j)
    (hError : ∀ j<n, ‖(1+L j)*V j-V (j+1)‖≤a j) :
    ‖U n-V n‖≤(∑ j ∈ Finset.range n,a j)*Real.exp ((n:ℝ)*c) := by
  let u (j : ℕ) := if j≤n then ‖U j-V j‖ else 0
  let b (j : ℕ) := if j<n then a j else 0
  have hu (j : ℕ) (_ : 0≤j) : u (j+1)≤(1+c)*u j+b j := by
    by_cases hj : j<n
    · have hj₀ : j≤n := hj.le
      have hj₁ : j+1≤n := hj
      simp only [u,b,ite_eq_left hj,ite_eq_left hj₀,ite_eq_left hj₁]
      have hKey : U (j+1)-V (j+1)=
          (1+L j)*(U j-V j)+((1+L j)*V j-V (j+1)) := by
        rw [hU j hj,mul_sub]
        abel
      have hNorm : ‖1+L j‖≤1+c :=
        (norm_add_le 1 (L j)).trans (by rw [norm_one]; gcongr; exact hL j hj)
      rw [hKey]
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))) (hError j hj))
    · have hn : ¬j+1≤n := by omega
      have hu₀ : 0≤u j := by unfold u; split_ifs <;> positivity
      rw [show u (j+1)=0 by simp [u,hn],show b j=0 by simp [b,hj],add_zero]
      exact mul_nonneg (by positivity) hu₀
  have hInit : u 0=0 := by simp [u,h₀]
  have hb (j : ℕ) (_ : 0≤j) : 0≤b j := by
    by_cases hj : j<n
    · simpa only [b,ite_eq_left hj] using ha j hj
    · simp [b,hj]
  have h := discrete_gronwall (u:=u) (b:=b) (c:=fun _ ↦ c)
    (n₀:=0) hInit.ge hu (fun _ _ ↦ hc) hb (Nat.zero_le n)
  rw [hInit,zero_add,Nat.Ico_zero_eq_range,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hSum : (∑ j ∈ Finset.range n,b j)=(∑ j ∈ Finset.range n,a j) := by
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  rw [hSum] at h
  simpa only [u,ite_eq_left le_rfl] using h

end NHBandPoisson
