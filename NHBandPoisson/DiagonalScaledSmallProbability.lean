module

public import NHBandPoisson.DiagonalLogSmallProbability

/-! A sufficiently slow shrinking threshold preserves a positive
scaled small-value probability along a uniform diagonal. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_diagonal_scaled_small_probability {ι : Type*} {S : ℕ → Set ι}
    (hS : Monotone S) {F : ℕ → ι → ℝ → ℝ} {G A : ℝ → ℝ} {K : ℝ} (hK₀ : 0 < K)
    (hA : ∀ t > (0:ℝ), 0 < A t)
    (hK : Tendsto (fun x : ℝ ↦ A x*G x) (𝓝[>] 0) (𝓝 K))
    (hF : ∀ k : ℕ, ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let t := ((N n:ℝ)+1)⁻¹
        0 < F n i t ∧ |A t*F n i t-K| < ε := by
  let T (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hT (j : ℕ) : 0 < T j := by unfold T; positivity
  have hE (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S k, |F n i (T k)-G (T k)| < T k/A (T k) :=
    hF k (T k) (hT k) _ (div_pos (hT k) (hA _ (hT k)))
  obtain ⟨N,hMono,hN,hApp⟩ := exists_monotone_atTop_diagonal hE
  let t (n : ℕ) := T (N n)
  have hPhi : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  refine ⟨N,hMono,hN,?_⟩
  intro k ε hε
  let δ := min ε (K/2)
  have hδ : 0 < δ := lt_min hε (half_pos hK₀)
  have hR := Metric.tendsto_nhds.mp (hK.comp hPhi) (δ/2) (half_pos hδ)
  have hZ := (hPhi.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [hApp,hN.eventually (eventually_ge_atTop k),hR,hZ] with n hApp hn hRef hZ i hi
  have ht : 0 < t n := hT _
  have hPos := hA _ ht
  let w := A (t n)
  let f := F n i (t n)
  let g := G (t n)
  have he : |f-g| < t n/w := hApp i (hS hn hi)
  have hRelative : |w*(f-g)| < δ/2 := by
    rw [abs_mul,abs_of_pos hPos,mul_comm w]
    exact ((lt_div_iff₀ hPos).mp he).trans hZ
  have hAbsolute : |w*g-K| < δ/2 := by
    simpa only [Real.dist_eq,Function.comp_apply] using hRef
  have hTotal : |w*f-K| < δ := by
    rw [show w*f-K = w*(f-g)+(w*g-K) by ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add hRelative hAbsolute).trans_eq (by ring))
  have hP : 0 < w*f := by
    have hLower := (abs_lt.mp hTotal).1
    linarith only [hLower,min_le_right ε (K/2),hK₀]
  exact ⟨pos_of_mul_pos_right hP hPos.le,hTotal.trans_le (min_le_left _ _)⟩

end NHBandPoisson
