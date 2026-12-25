module

public import NHBandPoisson.CrossoverDriverCubicShearReplacement
public import NHBandPoisson.CrossoverNormalizedQuadraticDriverLaw

/-! All shear closures can be removed from the positive cubic
Taylor statistic under the exact normalized quadratic reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "I[" k "]" => Fin 2 × GinibreHermitianComponent (k + 1)
local notation "R[" k "]" => (Fin 3 → I[k]) × (Fin 3 → Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

theorem measurable_crossoverDriverCubicScore {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) (cutoff : ℕ) :
    Measurable (crossoverDriverCubicScore (n := n) (k := k) K q s cutoff) := by
  let F (p : P[n,k+1]) : ℂ :=
    ∑ b : R[k], if crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) then
      crossoverFrameCubicComplexWeight k q b *
        crossoverDriverCubicMonomialSum K s cutoff (crossoverFrameCubicComplexIndex b) p else 0
  have hF : Measurable F := by
    apply Finset.measurable_fun_sum
    intro b _
    by_cases hb : crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b)
    · simp only [hb, ite_true]
      have h : Measurable (crossoverDriverCubicMonomialSum K s cutoff (crossoverFrameCubicComplexIndex b)) :=
        Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_prod _ fun d _ ↦
          measurable_crossoverStandardizedDriverHybridComponent K s cutoff
            (crossoverFrameAdjacentSitePerm (n + 1) ((crossoverFrameCubicComplexIndex b) d).1 i)
            ((crossoverFrameCubicComplexIndex b) d).2
      exact h.const_mul _
    · simp only [ite_eq_right hb]
      exact measurable_const
  have h (p : P[n,k+1]) : crossoverDriverCubicScore K q s cutoff p = (F p).re := by
    have he := ofReal_crossoverDriverCubicScore_eq_balanced_sum K q s cutoff p
    exact congrArg Complex.re he
  rw [funext h]
  exact Complex.continuous_re.measurable.comp hF

theorem measurable_crossoverDriverCubicShearDifference {n k : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (q s : ℝ) :
    Measurable (crossoverDriverCubicShearDifference (n := n) (k := k) K q s) := by
  let F (p : P[n,k+1]) :=
    (crossoverDriverCubicScore K q s (k + 1) p - crossoverDriverCubicScore K q s 0 p) / s
  have hF : Measurable F := ((measurable_crossoverDriverCubicScore K q s (k + 1)).sub
    (measurable_crossoverDriverCubicScore K q s 0)).div_const _
  have h : F = crossoverDriverCubicShearDifference K q s :=
    funext (crossoverDriverCubicScore_endpoint_difference K q s)
  exact h ▸ hF

set_option maxHeartbeats 7300000 in
theorem tendsto_measure_crossoverNormalizedDriverCubicShearDifference
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n) {p |
      ε ≤ |crossoverDriverCubicShearDifference (ginibreCyclicComplexRowCovariance (l n) (q n) (W n))
        (q n) (Real.sqrt (W n)) p|}) atTop (𝓝 0) := by
  let F (n : ℕ) (p : P[l n,k+1]) :=
    crossoverDriverCubicShearDifference (ginibreCyclicComplexRowCovariance (l n) (q n) (W n))
      (q n) (Real.sqrt (W n)) p
  let s (n : ℕ) : Set P[l n,k+1] := {p | ε ≤ |F n p|}
  have hF (n : ℕ) : Measurable (F n) := measurable_crossoverDriverCubicShearDifference _ _ _
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le measurable_const (continuous_abs.measurable.comp (hF n))
  refine tendsto_crossoverNormalizedQuadraticDriverLaw_event_zero q hq₀ hq₀' hδ hδ' hq hBulk
    hQL l hL W hW hτ hRatio k hFin s hs ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  apply (tendsto_add_atTop_iff_nat N).mp
  have hShift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := (tendsto_add_atTop_iff_nat N).2 tendsto_id
  have hTail := hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)
  exact tendsto_measure_crossoverDriverCubicShearDifference hδ hδ' k
    (fun n ↦ l (n + N)) (fun n ↦ q (n + N)) (fun n ↦ W (n + N))
    (fun n ↦ hq (n + N)) (fun n ↦ hBulk (n + N)) (fun n ↦ hW (n + N)) (hWide.comp hShift)
    (fun n ↦ hN (n + N) (by omega)) (hShift.eventually hTail) hε

end NHBandPoisson
