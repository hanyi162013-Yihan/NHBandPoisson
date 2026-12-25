module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Absolute convergence at fixed positive thresholds gives relative
accuracy along a sufficiently slow sequence of shrinking thresholds. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_diagonal_log_small_probability {ι : Type*} {S : ℕ → Set ι}
    (hS : Monotone S) {F : ℕ → ι → ℝ → ℝ} {G : ℝ → ℝ} {K : ℝ}
    (hG : ∀ x > (0:ℝ), 0 < G x)
    (hK : Tendsto (fun x : ℝ ↦ x*Real.log (G x)) (𝓝[>] 0) (𝓝 K))
    (hF : ∀ k : ℕ, ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
      |F n i x-G x| < ε) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k,
        let t := ((N n:ℝ)+1)⁻¹
        0 < F n i t ∧ |t*Real.log (F n i t)-K| < ε := by
  let T (j : ℕ) := ((j:ℝ)+1)⁻¹
  have hT (j : ℕ) : 0 < T j := by unfold T; positivity
  have hE (k : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ S k, |F n i (T k)-G (T k)| < G (T k)/2 :=
    hF k (T k) (hT k) _ (half_pos (hG _ (hT k)))
  obtain ⟨N,hMono,hN,hApp⟩ := exists_monotone_atTop_diagonal hE
  let t (n : ℕ) := T (N n)
  have hPhi : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hN
  have hRef := hK.comp hPhi
  have hSmall : Tendsto (fun n ↦ t n*Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hPhi.mono_right nhdsWithin_le_nhds).mul_const (Real.log 2)
  refine ⟨N,hMono,hN,?_⟩
  intro k ε hε
  have hR := Metric.tendsto_nhds.mp hRef (ε/2) (half_pos hε)
  have hZ := hSmall.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hApp,hN.eventually (eventually_ge_atTop k),hR,hZ] with n hA hn hRef hZ i hi
  have ht : 0 < t n := hT _
  have hg := hG _ ht
  let g := G (t n)
  let f := F n i (t n)
  have he : |f-g| < g/2 := hA i (hS hn hi)
  have hRange : g/2 < f ∧ f < 2*g := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp he
    exact ⟨by linarith,by linarith⟩
  have hf : 0 < f := (half_pos hg).trans hRange.1
  have hLo := Real.log_le_log (half_pos hg) hRange.1.le
  have hHi := Real.log_le_log hf hRange.2.le
  rw [Real.log_div hg.ne' (by norm_num)] at hLo
  rw [Real.log_mul (by norm_num) hg.ne'] at hHi
  have hL : |Real.log f-Real.log g| ≤ Real.log 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hRelative : |t n*(Real.log f-Real.log g)| < ε/2 := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hL ht.le).trans_lt hZ
  have hAbsolute : |t n*Real.log g-K| < ε/2 := by
    simpa only [Real.dist_eq,Function.comp_apply] using hRef
  refine ⟨hf,?_⟩
  change |t n*Real.log f-K| < ε
  rw [show t n*Real.log f-K =
      t n*(Real.log f-Real.log g)+(t n*Real.log g-K) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hRelative hAbsolute).trans_eq (by ring))

end NHBandPoisson
