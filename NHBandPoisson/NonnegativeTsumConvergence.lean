module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic.Ring

/-! Pointwise convergence and convergence of total nonnegative mass
give convergence in the sum of absolute differences. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tsum_abs_sub_of_nonneg {α β : Type*} {l : Filter α}
    {f : α → β → ℝ} {g : β → ℝ}
    (hf : ∀ n i, 0 ≤ f n i) (hg : ∀ i, 0 ≤ g i)
    (hfS : ∀ n, Summable (f n)) (hgS : Summable g)
    (hPoint : ∀ i, Tendsto (fun n ↦ f n i) l (𝓝 (g i)))
    (hTotal : Tendsto (fun n ↦ ∑' i, f n i) l (𝓝 (∑' i, g i))) :
    Tendsto (fun n ↦ ∑' i, |f n i-g i|) l (𝓝 0) := by
  let d (n : α) (i : β) := min (f n i) (g i)
  have hD (n : α) (i : β) : ‖d n i‖ ≤ g i := by
    rw [Real.norm_of_nonneg (le_min (hf n i) (hg i))]
    exact min_le_right _ _
  have hDS (n : α) : Summable (d n) := hgS.of_norm_bounded (hD n)
  have hDLim (i : β) : Tendsto (fun n ↦ d n i) l (𝓝 (g i)) := by
    simpa only [min_self] using (hPoint i).min (tendsto_const_nhds (x := g i))
  have hMin := tendsto_tsum_of_dominated_convergence hgS hDLim (Eventually.of_forall hD)
  have h := (hTotal.add (tendsto_const_nhds (x := ∑' i, g i))).sub (tendsto_const_nhds.mul hMin :
    Tendsto (fun n ↦ 2*(∑' i, d n i)) l (𝓝 (2*(∑' i, g i))))
  have hZero : (∑' i, g i)+(∑' i, g i)-2*(∑' i, g i) = 0 := by ring
  rw [hZero] at h
  refine h.congr fun n ↦ ?_
  have e (i : β) : |f n i-g i| = f n i+g i-2*d n i := by
    rcases le_total (f n i) (g i) with hi | hi
    · rw [abs_of_nonpos (sub_nonpos.mpr hi),show d n i = f n i from min_eq_left hi]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hi),show d n i = g i from min_eq_right hi]
      ring
  simp_rw [e]
  rw [((hfS n).add hgS).tsum_sub ((hDS n).mul_left _),(hfS n).tsum_add hgS,tsum_mul_left]

end NHBandPoisson
