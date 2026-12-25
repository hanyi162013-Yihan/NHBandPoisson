module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

/-! A slowly growing integer scale absorbs a uniformly vanishing error
on each set of an increasing family of parameter ranges. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_monotone_atTop_diagonal_all_scaled_uniform_errors
    {ι α : Type*} {S : ℕ → Set ι} (hS : Monotone S)
    {F : ℕ → ι → α → ℝ} {G : α → ℝ}
    (hF : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ q : ℕ, ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
        |(N n:ℝ)^q*(F n i x-G x)| < ε := by
  let A (k : ℕ) := ((k:ℝ)+1)^(k+1)
  have hA (k : ℕ) : 0 < A k := by unfold A; positivity
  have hE (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x, |F n i x-G x| ≤ (A k)⁻¹ := by
    filter_upwards [hF k _ (inv_pos.mpr (hA k))] with n hn i hi x
    exact (hn i hi x).le
  obtain ⟨N,hMono,hN,hGood⟩ := exists_monotone_atTop_diagonal hE
  refine ⟨N,hMono,hN,?_⟩
  have hInv : Tendsto (fun n ↦ ((N n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  intro q k ε hε
  filter_upwards [hGood,hInv.eventually (gt_mem_nhds hε),hN.eventually (eventually_ge_atTop k),
    hN.eventually (eventually_ge_atTop q)]
    with n hn hSmall hk hq i hi x
  let a := (N n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have h₁ : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) (N n)]
  have h₂ : (N n:ℝ) ≤ a := by unfold a; linarith
  have hB : (N n:ℝ)^q*(A (N n))⁻¹ ≤ a⁻¹ := by
    change (N n:ℝ)^q*(a^(N n+1))⁻¹ ≤ a⁻¹
    calc
      _ ≤ a^(N n)*(a^(N n+1))⁻¹ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ q).trans (pow_le_pow_right₀ h₁ hq)) (by positivity)
      _ = _ := by rw [pow_succ,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),mul_one]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N n:ℝ)^q)]
  exact ((mul_le_mul_of_nonneg_left (hn i (hS hk hi) x) (by positivity)).trans hB).trans_lt hSmall

theorem exists_monotone_atTop_diagonal_scaled_uniform_error
    {ι α : Type*} (p : ℕ) {S : ℕ → Set ι} (hS : Monotone S)
    {F : ℕ → ι → α → ℝ} {G : α → ℝ}
    (hF : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ q ≤ p, ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x,
        |(N n:ℝ)^q*(F n i x-G x)| < ε := by
  obtain ⟨N,hMono,hN,h⟩ := exists_monotone_atTop_diagonal_all_scaled_uniform_errors hS hF
  exact ⟨N,hMono,hN,fun q _ ↦ h q⟩

end NHBandPoisson
