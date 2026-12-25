module

public import PeriodicBands.InitialPhysicalMinors

/-! # The initial w-q row support event, uniformly for q at most w/4 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sparseMinorDimension_eventually_four_mul_le :
    ∀ᶠ w : ℕ in atTop, 4 * sparseMinorDimension w ≤ w := by
  have hSmall := sparseMinorDimension_ratio_tendsto_zero.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with w hSmall hw
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have h := (div_lt_iff₀ hwr).mp hSmall
  have hReal : (4 : ℝ) * sparseMinorDimension w ≤ w := by linarith
  exact_mod_cast hReal

theorem FixedEntryConcentration.initial_prefix_minor_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell δ p : ℝ}
    (hSmall : FixedEntryConcentration laws ell δ p) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ w : ℕ in atTop, ∀ tags : ℕ → Fin w → F, ∀ θ : ℕ → Fin w → ℝ,
      (∀ n j, ell ≤ θ n j) → ∀ D : ℕ → Fin w → ℂ, ∀ q : ℕ, 4 * q ≤ w →
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        (finiteHistoryPrefix (Nat.sub_le w q) ⁻¹' InitialPhysicalMinorFailure δ θ D (w - q)) ≤
          Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
            Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) := by
  filter_upwards [hSmall.initial_physical_minors_exponential hδ hp hp1,
    sparseMinorDimension_eventually_four_mul_le] with w hAll hk
  intro tags θ hθ D q hq
  have hDim : sparseMinorDimension w ≤ w - q := by omega
  have hRows : sparseMinorDimension w + (w - q - sparseMinorDimension w) = w - q := by omega
  have hSurplus : w ≤ 2 * (w - q - sparseMinorDimension w) := by omega
  have hSurplusReal : (w : ℝ) / 2 ≤ (w - q - sparseMinorDimension w : ℕ) := by
    have h : (w : ℝ) ≤ 2 * (w - q - sparseMinorDimension w : ℕ) := by exact_mod_cast hSurplus
    linarith
  have hN : sparseMinorDimension w + (w - q - sparseMinorDimension w) ≤ w := by omega
  have hGeneral : ∀ n : ℕ, n = sparseMinorDimension w + (w - q - sparseMinorDimension w) →
      ∀ hn : n ≤ w,
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i.val j)).law))).real
        (finiteHistoryPrefix hn ⁻¹' InitialPhysicalMinorFailure δ θ D n) ≤
          Real.exp ((greedyExponentialParameter p / (1 - greedyExponentialParameter p * p)) * (p / (1 - p))) *
            Real.exp (-(Real.log (greedyExponentialParameter p) / 4) * w) := by
    intro n heq
    subst n
    intro hn
    exact hAll tags θ hθ D (w - q - sparseMinorDimension w) hSurplusReal w hn
  exact hGeneral (w - q) hRows.symm (Nat.sub_le w q)

end PeriodicBands
