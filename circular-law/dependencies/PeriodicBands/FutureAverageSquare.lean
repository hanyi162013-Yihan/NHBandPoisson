module

public import PeriodicBands.SquareResamplingAverages
public import PeriodicBands.ProbabilityAreaBudgets
public import EllipticLaw.Appendix.FutureAveragingCoherence

/-! # Uniform resampling square budgets pass to Doob increments -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {N : ℕ} {E : Fin N → Type*} [∀ i, MeasurableSpace (E i)]

theorem futureAverage_resampling_square_bound
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    (c : ℕ → ℝ) (hc : ∀ k < N, 0 ≤ c k)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2 ∂(μ i).prod (μ i)) ≤ c i.val)
    (k : ℕ) (hk : k < N) (x : (j : Fin N) → E j)
    (hi : Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ)) :
    Integrable (fun p : E ⟨k, hk⟩ × E ⟨k, hk⟩ =>
      (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.1) -
        futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.2)) ^ 2) ((μ ⟨k, hk⟩).prod (μ ⟨k, hk⟩)) ∧
      (∫ p : E ⟨k, hk⟩ × E ⟨k, hk⟩,
        (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.1) -
          futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.2)) ^ 2 ∂(μ ⟨k, hk⟩).prod (μ ⟨k, hk⟩)) ≤ c k := by
  let i : Fin N := ⟨k, hk⟩
  let ν := Measure.pi μ
  let G := fun y : (j : Fin N) → E j => F (fixedPrefix k x y)
  have hGm : Measurable G := hF.comp ((fixedPrefix_measurable k).comp (measurable_const.prodMk measurable_id))
  let H := fun p : E i × ((j : Fin N) → E j) => G (Function.update p.2 i p.1)
  have hHm : Measurable H := hGm.comp ((coordinateResampling_measurable i).comp measurable_swap)
  have hHi : Integrable H ((μ i).prod ν) :=
    ((coordinateResampling_measurePreserving μ i).integrable_comp_of_integrable hi).swap
  have hEval (u : E i) (y : (j : Fin N) → E j) : H (u, y) = F (Function.update (fixedPrefix k x y) i u) := by
    dsimp only [H, G]
    rw [fixedPrefix_update_future k x y i le_rfl u]
  let R := fun p : (E i × E i) × ((j : Fin N) → E j) => (H (p.1.1, p.2) - H (p.1.2, p.2)) ^ 2
  have hRm : Measurable R :=
    ((hHm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hHm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  have hSection (y : (j : Fin N) → E j) : Integrable (fun p : E i × E i => R (p, y)) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, R (p, y) ∂(μ i).prod (μ i)) ≤ c k := by
    simpa only [R, hEval, i] using hRes i (fixedPrefix k x y)
  have hBudget := probability_times_area_integral_bound ((μ i).prod (μ i)) ν R hRm
    (fun p => sq_nonneg _) (fun y => (hSection y).1) (hc k hk) (fun y => (hSection y).2)
  have hTotal : (∫ p, R p ∂((μ i).prod (μ i)).prod ν) ≤ c k := by
    simpa only [probReal_univ, one_mul] using hBudget.2
  have hContract := averaged_resampling_square (μ i) ν hHm hHi hBudget.1
  have hMean (u : E i) : (∫ y, H (u, y) ∂ν) = futureAverage μ F (k + 1) (Function.update x i u) := by
    unfold futureAverage
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change H (u, y) = F (fixedPrefix (k + 1) (Function.update x i u) y)
    rw [hEval, fixedPrefix_succ_update k hk x y u]
  exact ⟨by simpa only [hMean, i] using hContract.1,
    by simpa only [hMean, i] using hContract.2.trans hTotal⟩

theorem futureAverage_centered_square_step
    (μ : (i : Fin N) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    (c : ℕ → ℝ) (hc : ∀ k < N, 0 ≤ c k)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, (F (Function.update x i p.1) - F (Function.update x i p.2)) ^ 2 ∂(μ i).prod (μ i)) ≤ c i.val)
    (k : ℕ) (hk : k < N) (x : (j : Fin N) → E j)
    (hi : Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ)) :
    Integrable (fun z : E ⟨k, hk⟩ => futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x) (μ ⟨k, hk⟩) ∧
    Integrable (fun z : E ⟨k, hk⟩ => (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x) ^ 2) (μ ⟨k, hk⟩) ∧
    (∫ z : E ⟨k, hk⟩, futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x ∂μ ⟨k, hk⟩) = 0 ∧
    (∫ z : E ⟨k, hk⟩, (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x) ^ 2 ∂μ ⟨k, hk⟩) ≤ c k := by
  let i : Fin N := ⟨k, hk⟩
  let f := fun z : E i => futureAverage μ F (k + 1) (Function.update x i z)
  have hCoh := futureAverage_coherence μ k hk x hi
  have hRes' := futureAverage_resampling_square_bound μ hF c hc hRes k hk x hi
  have hm : Measurable f := (futureAverage_measurable μ hF (k + 1)).comp
    ((coordinateResampling_measurable i).comp (measurable_const.prodMk measurable_id))
  have hCentered := resampling_centered_square (μ i) hm hCoh.1 hRes'.1
  rw [hCoh.2] at hCentered
  have hDiff := hCoh.1.sub (integrable_const (futureAverage μ F k x))
  have hZero : (∫ z : E i, f z - futureAverage μ F k x ∂μ i) = 0 := by
    rw [integral_sub hCoh.1 (integrable_const _), hCoh.2]
    simp
  exact ⟨hDiff, hCentered.1, hZero, hCentered.2.trans hRes'.2⟩

end PeriodicBands
