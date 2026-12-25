module

public import NHBandPoisson.OpenPathCenteredWidthCutoff

/-! Lower powers of a growing cutoff are negligible relative to its
defining power. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_cutoff_pow_div_of_pow {T S : ℕ → ℝ}
    (hT : ∀ n, 1 ≤ T n) (hTL : Tendsto T atTop atTop) {d : ℕ}
    (hPow : ∀ n, T n ^ d = S n) {j : ℕ} (hj : j < d) :
    Tendsto (fun n ↦ T n ^ j / S n) atTop (𝓝 0) := by
  let k := d - j
  have hk : k ≠ 0 := by unfold k; omega
  have hEq : k + j = d := Nat.sub_add_cancel hj.le
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT n) hk) hTL)
  refine h.congr fun n ↦ ?_
  change (T n ^ k)⁻¹ = T n ^ j / S n
  rw [← hPow, ← hEq, pow_add]
  field_simp [(zero_lt_one.trans_le (hT n)).ne']

end NHBandPoisson
