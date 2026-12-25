module

public import PeriodicBands.RealEntryLaw
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Every centered unit-variance complex law supplies separated independent pairs -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4 Filter
open scoped ComplexConjugate Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem complex_entry_independent_pair_square_mean (L : CenteredUnitLaw) :
    Integrable (fun q : ℂ × ℂ => ‖q.1 - q.2‖ ^ 2) (L.law.prod L.law) ∧
      (∫ q : ℂ × ℂ, ‖q.1 - q.2‖ ^ 2 ∂L.law.prod L.law) = 2 := by
  have hF : MemLp (fun q : ℂ × ℂ => q.1) 2 (L.law.prod L.law) :=
    L.memLp.comp_measurePreserving measurePreserving_fst
  have hG : MemLp (fun q : ℂ × ℂ => q.2) 2 (L.law.prod L.law) :=
    L.memLp.comp_measurePreserving measurePreserving_snd
  have hInt := (memLp_two_iff_integrable_sq_norm (hF.sub hG).aestronglyMeasurable).mp (hF.sub hG)
  have hF₂ : Integrable (fun q : ℂ × ℂ => ‖q.1‖ ^ 2) (L.law.prod L.law) :=
    measurePreserving_fst.integrable_comp_of_integrable L.square_integrable
  have hG₂ : Integrable (fun q : ℂ × ℂ => ‖q.2‖ ^ 2) (L.law.prod L.law) :=
    measurePreserving_snd.integrable_comp_of_integrable L.square_integrable
  have hCross := complex_gram_integrable hF hG
  have hCrossMean : (∫ q : ℂ × ℂ, (q.1 * conj q.2).re ∂L.law.prod L.law) = 0 := by
    have hRe := integral_re hCross
    simp only [RCLike.re_eq_complex_re] at hRe
    rw [hRe, integral_prod_mul (f := fun z : ℂ => z) (g := fun z : ℂ => conj z), L.centered, zero_mul]
    rfl
  refine ⟨hInt, ?_⟩
  calc
    (∫ q : ℂ × ℂ, ‖q.1 - q.2‖ ^ 2 ∂L.law.prod L.law) =
        ∫ q : ℂ × ℂ, ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 2 * (q.1 * conj q.2).re ∂L.law.prod L.law := by
      apply integral_congr_ae
      exact ae_of_all _ (fun q => by simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub])
    _ = 2 := by
      have hCrossRe : Integrable (fun q : ℂ × ℂ => (q.1 * conj q.2).re) (L.law.prod L.law) := by
        simpa only [RCLike.re_eq_complex_re] using hCross.re
      have hSub := integral_sub (hF₂.add hG₂) (hCrossRe.const_mul 2)
      have hAdd := integral_add hF₂ hG₂
      simp only [Pi.add_apply] at hSub hAdd
      rw [hSub, hAdd,
        integral_const_mul, hCrossMean, integral_fun_fst (fun z : ℂ => ‖z‖ ^ 2),
        integral_fun_snd (fun z : ℂ => ‖z‖ ^ 2), L.variance,
        probReal_univ, one_smul]
      norm_num

theorem complex_entry_independent_pair_separation (L : CenteredUnitLaw) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < (L.law.prod L.law).real {q : ℂ × ℂ | δ ≤ ‖q.1 - q.2‖} := by
  classical
  by_contra h
  push_neg at h
  have hAE : ∀ᵐ q : ℂ × ℂ ∂L.law.prod L.law, ∀ n : ℕ, ‖q.1 - q.2‖ < 1 / (n + 1 : ℝ) := by
    apply ae_all_iff.mpr
    intro n
    have hZero : (L.law.prod L.law) {q : ℂ × ℂ | 1 / (n + 1 : ℝ) ≤ ‖q.1 - q.2‖} = 0 :=
      (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (h _ (by positivity)) measureReal_nonneg)
    apply ae_iff.mpr
    simpa only [not_lt] using hZero
  have hNorm : ∀ᵐ q : ℂ × ℂ ∂L.law.prod L.law, ‖q.1 - q.2‖ ^ 2 = 0 := by
    filter_upwards [hAE] with q hq
    have hLe : ‖q.1 - q.2‖ ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hq n).le)
    have hEq : ‖q.1 - q.2‖ = 0 := le_antisymm hLe (norm_nonneg _)
    rw [hEq, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hInt : (∫ q : ℂ × ℂ, ‖q.1 - q.2‖ ^ 2 ∂L.law.prod L.law) = 0 := by
    rw [integral_congr_ae hNorm, integral_zero]
  have hTwo := (complex_entry_independent_pair_square_mean L).2
  linarith

end PeriodicBands
