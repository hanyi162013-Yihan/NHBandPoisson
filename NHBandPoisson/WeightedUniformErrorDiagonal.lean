module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! A growing scale can absorb a prescribed positive weight and
every fixed polynomial loss in a uniformly vanishing error. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3700000 in
theorem exists_monotone_atTop_diagonal_all_weighted_uniform_errors
    {ι α : Type*} {S : ℕ → Set ι} (hS : Monotone S) {W : ℕ → ℝ} (hW : ∀ k, 0 < W k)
    {F : ℕ → ι → α → ℝ} {G : α → ℝ}
    (hF : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ q k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
        |(W (N n)*((N n:ℝ)+1)^q)*(F n i x-G x)| < ε := by
  let A (k : ℕ) := W k*((k:ℝ)+1)^(k+1)
  have hA (k : ℕ) : 0 < A k := mul_pos (hW k) (pow_pos (by positivity) _)
  have hE (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x, |F n i x-G x| ≤ (A k)⁻¹ := by
    filter_upwards [hF k _ (inv_pos.mpr (hA k))] with n hn i hi x
    exact (hn i hi x).le
  obtain ⟨N,hMono,hN,hGood⟩ := exists_monotone_atTop_diagonal hE
  have hInv : Tendsto (fun n ↦ ((N n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  refine ⟨N,hMono,hN,?_⟩
  intro q k ε hε
  filter_upwards [hGood,hInv.eventually (gt_mem_nhds hε),hN.eventually (eventually_ge_atTop k),
    hN.eventually (eventually_ge_atTop q)] with n hn hSmall hk hq i hi x
  let a := (N n:ℝ)+1
  let w := W (N n)
  have hw : 0 < w := hW _
  have ha : 0 < a := by unfold a; positivity
  have h₁ : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) (N n)]
  have hB : w*a^q*(A (N n))⁻¹ ≤ a⁻¹ := by
    change w*a^q*(w*a^(N n+1))⁻¹ ≤ a⁻¹
    calc
      _ = a^q*(a^(N n+1))⁻¹ := by field_simp [hw.ne',ha.ne']
      _ ≤ a^(N n)*(a^(N n+1))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hq) (by positivity)
      _ = _ := by rw [pow_succ,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),mul_one]
  change |(w*a^q)*(F n i x-G x)| < ε
  have hPos : 0 ≤ w*a^q := mul_nonneg (hW (N n)).le (pow_nonneg ha.le _)
  rw [abs_mul,abs_of_nonneg hPos]
  exact ((mul_le_mul_of_nonneg_left (hn i (hS hk hi) x) hPos).trans hB).trans_lt hSmall

end NHBandPoisson
