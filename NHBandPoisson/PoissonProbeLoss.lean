module

public import NHBandPoisson.PoissonRowProbe

/-! Close pairs force a loss in at least one of the two marked-row tests.
The replacement-row test is weighted by the raw row marks, the derivative
test by their normalized shares. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Classical

namespace NHBandPoisson

variable {W n : ℕ}

def poissonMissingProbeWeight (p : OpenSpectralSample W n) (α A : ℝ) : ℝ :=
  ∑ i, if PoissonRowProbe p i α A then 0 else poissonSampleMark p i

theorem poissonProbe_weight_of_multiple (hW : 0 < W) (hn : 0 < n)
    {α A c r : ℝ} (hα : 0 < α) (hA : 0 < A) (hc : 0 < c)
    (hr : r * Real.sqrt ((W*n:ℕ):ℝ) ≤ poissonProbeScale α A c)
    {z : ℂ} (p : OpenSpectralSample W n) (hSep : p.1.charpoly.Separable)
    (h : p ∈ openSpectralDiskMultipleHitEvent z r) :
    (∑ i, poissonSampleMark p i) ≤ poissonMissingProbeWeight p α A + poissonDerivativeWeight p c := by
  unfold poissonMissingProbeWeight poissonDerivativeWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ poissonSampleMark p i := poissonOpenMark_nonneg _ _ _
  split_ifs with hp hd hd
  · exact (zero_add _).ge
  · exact (poissonRowProbe_excludes_multiple hW hn hα hA hc hr p i hSep h.1 hp
      (le_of_not_gt hd) h.2).elim
  · exact le_add_of_nonneg_right hi
  · exact (add_zero _).ge

theorem poissonProbe_loss_of_multiple (hW : 0 < W) (hn : 0 < n)
    {α A a c r : ℝ} (hα : 0 < α) (hA : 0 < A) (ha : 0 < a) (hc : 0 < c)
    (hr : r * Real.sqrt ((W*n:ℕ):ℝ) ≤ poissonProbeScale α A c)
    {z : ℂ} (p : OpenSpectralSample W n) (hSep : p.1.charpoly.Separable)
    (hΓ : openSpectralAggregateRowMark p ≠ 0)
    (h : p ∈ openSpectralDiskMultipleHitEvent z r) :
    1 ≤ ENNReal.ofReal a * (openSpectralAggregateRowMark p)⁻¹ +
      ENNReal.ofReal (1/a) * ENNReal.ofReal (poissonMissingProbeWeight p α A) +
      poissonDerivativeShare p c := by
  let Γ := ∑ i, poissonSampleMark p i
  let F := poissonMissingProbeWeight p α A
  let D := poissonDerivativeWeight p c
  have hg : 0 < Γ := ENNReal.ofReal_pos.mp (by rw [poissonSampleMark_sum]; exact pos_iff_ne_zero.mpr hΓ)
  have hf : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ ite_nonneg le_rfl (poissonOpenMark_nonneg _ _ i)
  have hd : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ ite_nonneg (poissonOpenMark_nonneg _ _ i) le_rfl
  have hw : Γ ≤ F + D := poissonProbe_weight_of_multiple hW hn hα hA hc hr p hSep h
  have ht : 1 ≤ a / Γ + 1 / a * F + D / Γ := by
    rcases le_total Γ a with hle | hge
    · linarith only [(one_le_div hg).mpr hle,show 0 ≤ 1 / a * F by positivity,show 0 ≤ D / Γ by positivity]
    · have h' : F / Γ ≤ 1 / a * F :=
        (div_le_div_of_nonneg_left hf ha hge).trans_eq (by ring)
      have hsum := (one_le_div hg).mpr hw
      rw [add_div] at hsum
      linarith only [hsum,h',show 0 ≤ a / Γ by positivity]
  have he := ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_one,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_div_of_pos hg,
    ENNReal.ofReal_mul (by positivity),div_eq_mul_inv] at he
  rw [← poissonSampleMark_sum]
  exact he

/-- A measurable upper bound suffices for the missing-probe event.
No measurable choice of a successful replacement row is necessary. -/
def PoissonProbeTail : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η > 0, ∃ α > 0, ∃ A > 0, ∃ W₀ : ℕ,
    ∀ W n : ℕ, W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 →
    ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk δ →
    ∃ F : OpenSpectralSample W n → ℝ≥0∞, Measurable F ∧
      (∀ᵐ p ∂(openSpectralCountingLaw W n).restrict (openSpectralDiskEvent z r),
        ENNReal.ofReal (poissonMissingProbeWeight p α A) ≤ F p) ∧
      (∫⁻ p in openSpectralDiskEvent z r, F p ∂openSpectralCountingLaw W n) ≤
        ENNReal.ofReal (η * ((W*n:ℕ):ℝ)) * volume (ball z r)

end NHBandPoisson
