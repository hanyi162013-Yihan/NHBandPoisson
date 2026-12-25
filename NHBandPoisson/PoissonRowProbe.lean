module

public import NHBandPoisson.PoissonRowRatio

/-! Turn the estimates on the resampled row from Section 7.2 into a
separation statement at the natural disk scale, uniform in the bandwidth. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

def poissonProbeRadius (W n : ℕ) (α : ℝ) := α / Real.sqrt ((W*n:ℕ):ℝ)

def poissonProbeScale (α A c : ℝ) := min (α / 2) (c * α / (8 * A ^ 2))

/-- A supported replacement row meeting the pole, denominator and
upper derivative tests. The lower derivative test is treated separately. -/
def PoissonRowProbe (p : OpenSpectralSample W n) (i : Site W n) (α A : ℝ) : Prop :=
  let X := p.1
  let v := orderedEigenvalues X p.2
  let U := ball v (poissonProbeRadius W n α)
  ∃ b : BandVector W n, (∀ j, ¬OpenAdjacent i.1 j.1 → b j = 0) ∧
    (∀ u ∈ U, (X.updateRow i b).charpoly.eval u ≠ 0) ∧
    ‖poissonReplacementAction X i b v‖ ≤ A * Real.sqrt (poissonSampleMark p i) ∧
    ∀ u ∈ U, ‖deriv (poissonRowRatio X i b) u‖ ≤ A * W

theorem poissonProbeScale_pos {α A c : ℝ} (hα : 0 < α) (hA : 0 < A) (hc : 0 < c) :
    0 < poissonProbeScale α A c := by unfold poissonProbeScale; positivity

theorem poissonProbeScale_bounds (hW : 0 < W) (hn : 0 < n)
    {α A c r : ℝ} (hα : 0 < α) (hA : 0 < A) (hc : 0 < c)
    (hr : r * Real.sqrt ((W*n:ℕ):ℝ) ≤ poissonProbeScale α A c) :
    2 * r ≤ poissonProbeRadius W n α ∧
    4 * (A * W) * r < c * W / A * poissonProbeRadius W n α := by
  have ht : 0 < Real.sqrt ((W*n:ℕ):ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
  unfold poissonProbeRadius
  refine ⟨(le_div_iff₀ ht).mpr (by linarith),?_⟩
  have hh := (le_div_iff₀ (show 0 < 8 * A ^ 2 by positivity)).mp h₂
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  field_simp
  nlinarith only [hh,mul_pos hc hα]

theorem poissonRowProbe_excludes_multiple (hW : 0 < W) (hn : 0 < n)
    {α A c r : ℝ} (hα : 0 < α) (hA : 0 < A) (hc : 0 < c)
    (hr : r * Real.sqrt ((W*n:ℕ):ℝ) ≤ poissonProbeScale α A c)
    {z : ℂ} (p : OpenSpectralSample W n) (i : Site W n)
    (hSep : p.1.charpoly.Separable) (hj : p ∈ openSpectralDiskEvent z r)
    (hProbe : PoissonRowProbe p i α A)
    (hLarge : c * W ≤ (Real.sqrt (poissonSampleMark p i))⁻¹)
    (hN : 2 ≤ eigenvalueCountIn p.1 (ball z r)) : False := by
  let A₀ := p.1
  let j := p.2
  classical
  let U := ball z r
  have hEx : ∃ k, orderedEigenvalues A₀ k∈U ∧ k≠j := by
    by_contra! h
    have hs : (Finset.univ.filter (fun k ↦ orderedEigenvalues A₀ k∈U)) ⊆ {j} := by
      intro k hk
      exact Finset.mem_singleton.mpr (h k (Finset.mem_filter.mp hk).2)
    have hCard : eigenvalueCountIn A₀ U≤1 := by
      change (Finset.univ.filter (fun k ↦ orderedEigenvalues A₀ k∈U)).card≤1
      simpa only [Finset.card_singleton] using Finset.card_le_card hs
    exact (by decide : ¬ (2:ℕ)≤1) (hN.trans hCard)
  obtain ⟨k,hk,hkj⟩ := hEx
  let v := orderedEigenvalues A₀ j
  let w := orderedEigenvalues A₀ k
  have hDiff : w-v≠0 := sub_ne_zero.mpr ((orderedEigenvalues_injective_of_separable hSep).ne hkj)
  have hNorm : w-v∈ball (0:ℂ) (2*r) := by
    have hw : dist w z<r := hk
    have hv : dist z v<r := by rw [dist_comm]; exact hj
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    linarith only [dist_triangle w z v, hw, hv]
  let ρ := poissonProbeRadius W n α
  have hρ : 0 < ρ := by unfold ρ poissonProbeRadius; positivity
  obtain ⟨b,_,hp,hb,hupper⟩ := hProbe
  have hv : p.1.charpoly.IsRoot v := orderedEigenvalues_isRoot _ _
  have hw : p.1.charpoly.IsRoot w := orderedEigenvalues_isRoot _ _
  have hl := poissonRowRatio_deriv_lower p.1 i b hSep hv (hp v (mem_ball_self hρ)) hA
    (poissonOpenMark_nonneg _ _ _) hb
  obtain ⟨hsmall,hscale⟩ := poissonProbeScale_bounds hW hn hα hA hc hr
  have he : poissonRowRatio p.1 i b w = poissonRowRatio p.1 i b v := by
    simp [poissonRowRatio,show p.1.charpoly.eval v = 0 from hv,show p.1.charpoly.eval w = 0 from hw]
  have hdist : dist w v < 2 * r := by simpa [dist_eq_norm] using hNorm
  exact poisson_second_zero_exclusion hρ (by positivity) hsmall hscale
    (sub_ne_zero.mp hDiff) hdist he (analyticOnNhd_poissonRowRatio _ _ _ hp)
    ((div_le_div_of_nonneg_right hLarge hA.le).trans hl) hupper

end NHBandPoisson
