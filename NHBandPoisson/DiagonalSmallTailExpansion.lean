module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! One slowly decreasing threshold transfers every fixed order
of a rescaled small-value expansion. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_diagonal_smallTailExpansion {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S)
    {F : ℕ → ι → ℝ → ℝ} {G A : ℝ → ℝ} {P : ℕ → ℝ → ℝ} {K : ℕ → ℝ}
    (hA : ∀ t > (0:ℝ), 0 < A t)
    (hK : ∀ m : ℕ, Tendsto (fun x : ℝ ↦ (A x*G x-P m x)/x^m) (𝓝[>] 0) (𝓝 (K m)))
    (hF : ∀ k : ℕ, ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ m k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let t := ((N n:ℝ)+1)⁻¹
        |(A t*F n i t-P m t)/t^m-K m| < ε := by
  let T (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hT (j : ℕ) : 0 < T j := by unfold T; positivity
  have hT₁ (j : ℕ) : T j ≤ 1 := by
    have hj : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    exact inv_le_one_of_one_le₀ hj
  have hE (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S k, |F n i (T k)-G (T k)| < (T k)^(k+1)/A (T k) :=
    hF k (T k) (hT k) _ (div_pos (pow_pos (hT k) _) (hA _ (hT k)))
  obtain ⟨N,hMono,hN,hApp⟩ := exists_monotone_atTop_diagonal hE
  let t (n : ℕ) := T (N n)
  have hPhi : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  refine ⟨N,hMono,hN,?_⟩
  intro m k ε hε
  have hR := Metric.tendsto_nhds.mp ((hK m).comp hPhi) (ε/2) (half_pos hε)
  have hZ := (hPhi.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hApp,hN.eventually (eventually_ge_atTop k),hN.eventually (eventually_ge_atTop m),
    hR,hZ] with n hApp hn hm hRef hZ i hi
  have ht : 0 < t n := hT _
  have hPos := hA _ ht
  let w := A (t n)
  let f := F n i (t n)
  let g := G (t n)
  let p := P m (t n)
  have he : |f-g| < (t n)^(N n+1)/w := hApp i (hS hn hi)
  have hRelative : |w*(f-g)/(t n)^m| < ε/2 := by
    have hB : (t n)^(N n) ≤ (t n)^m := pow_le_pow_of_le_one ht.le (hT₁ _) hm
    rw [abs_div,abs_of_pos (pow_pos ht _),abs_mul,abs_of_pos hPos]
    have hMul := (lt_div_iff₀ hPos).mp he
    rw [mul_comm] at hMul
    calc
      _ < (t n)^(N n+1)/(t n)^m := div_lt_div_of_pos_right hMul (pow_pos ht _)
      _ ≤ t n := (div_le_iff₀ (pow_pos ht _)).mpr
        (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hB ht.le)
      _ < ε/2 := hZ
  have hAbsolute : |(w*g-p)/(t n)^m-K m| < ε/2 := by
    simpa only [Real.dist_eq,Function.comp_apply] using hRef
  change |(w*f-p)/(t n)^m-K m| < ε
  rw [show (w*f-p)/(t n)^m-K m = w*(f-g)/(t n)^m+((w*g-p)/(t n)^m-K m) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hRelative hAbsolute).trans_eq (by ring))

end NHBandPoisson
