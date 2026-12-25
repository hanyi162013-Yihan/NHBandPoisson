module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic

/-! A maximum principle for the geometric boundary layer in Appendix A.2. -/

@[expose] public section

namespace NHBandPoisson

/-- Local clipping by an interior neighbor yields exponential attenuation
of the boundary contribution with depth. -/
theorem local_clipping_le_boundaryBarrier {I : Type*} [Fintype I]
    (a : I → ℝ) (depth : I → ℕ) {K g τ : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1)
    (hBoundary : ∀ i, depth i = 0 → a i ≤ K)
    (hLocal : ∀ i, depth i ≠ 0 → g < a i →
      ∃ j, depth i ≤ depth j+1 ∧ a i ≤ τ * a j) :
    ∀ i, a i ≤ max g (K * τ^depth i) := by
  classical
  intro i
  let B (j : I) := max g (K*τ^depth j)
  let E (j : I) := a j - B j
  change a i ≤ B i
  by_contra! hi
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ E ⟨i,Finset.mem_univ _⟩
  have hkpos : 0 < E k := (sub_pos.mpr hi).trans_le (hk i (Finset.mem_univ _))
  have hkb : B k < a k := sub_pos.mp hkpos
  have hkd : depth k ≠ 0 := by
    intro hz
    have hBound : K ≤ B k := by
      dsimp only [B]
      rw [hz, pow_zero, mul_one]
      exact le_max_right _ _
    exact (not_lt_of_ge ((hBoundary k hz).trans hBound)) hkb
  obtain ⟨j, hdepth, hj⟩ := hLocal k hkd ((le_max_left _ _).trans_lt hkb)
  have hτg : τ * g ≤ g := by nlinarith only [mul_nonneg (sub_nonneg.mpr hτ₁.le) hg]
  have hp : τ * (K*τ^depth j) ≤ K*τ^depth k := by
    calc
      _ = K*τ^(depth j+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ₀ hτ₁.le hdepth) hK
  have hB : τ * B j ≤ B k := by
    dsimp only [B]
    by_cases h : g ≤ K*τ^depth j
    · rw [max_eq_right h]
      exact hp.trans (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge h)]
      exact hτg.trans (le_max_left _ _)
  have hE : τ * E j ≤ τ * E k := mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) hτ₀
  have hpos : 0 < (1-τ)*E k := mul_pos (sub_pos.mpr hτ₁) hkpos
  dsimp only [E] at hE hpos
  linarith

/-- The distance of a bond index to the nearer endpoint of the path. -/
def pathBondDepth {n : ℕ} (i : Fin n) : ℕ := min i.val (n-1-i.val)

theorem pathBondDepth_le_prev_add_one {n : ℕ} (i : Fin n) (h : 0 < i.val) :
    pathBondDepth i ≤ pathBondDepth (⟨i.val-1, by have := i.isLt; omega⟩ : Fin n)+1 := by
  unfold pathBondDepth
  simp only
  have := i.isLt
  omega

theorem pathBondDepth_le_next_add_one {n : ℕ} (i : Fin n) (h : i.val+1 < n) :
    pathBondDepth i ≤ pathBondDepth (⟨i.val+1,h⟩ : Fin n)+1 := by
  unfold pathBondDepth
  simp only
  have := i.isLt
  omega

end NHBandPoisson
