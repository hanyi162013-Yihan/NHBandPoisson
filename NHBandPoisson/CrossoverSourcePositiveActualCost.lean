module

public import NHBandPoisson.CrossoverSourcePositiveFiniteCost
public import NHBandPoisson.CrossoverSourcePositiveAnchoredLimit
public import NHBandPoisson.GinibrePhysicalGradeZeroMeasurable

/-! The actual leading positive quadratic source cost converges to the
continuum normalized Gram cost in probability on the quadratic reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

theorem crossoverSourcePositiveFiniteCost_nonneg {k l : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (T : M[k+1]) (u : U[k+1,l]) : 0 ≤ crossoverSourcePositiveFiniteCost W T u :=
  mul_nonneg hW (ginibreRingPhysicalSchurCost_nonneg _ _)

theorem measurable_crossoverSourcePositiveFiniteCost {k l : ℕ} (W : ℝ) (T : M[k+1]) :
    Measurable (crossoverSourcePositiveFiniteCost (l := l) W T) :=
  (measurable_ginibreRingPhysicalSchurCost.comp (measurable_id.prodMk measurable_const)).const_mul _

set_option maxHeartbeats 6600000 in
theorem tendsto_measureReal_crossoverSourcePositive_actualCost_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    Tendsto (fun n ↦ (μ n).real {u | ε < |crossoverSourcePositiveFiniteCost (W n) T u -
      crossoverSourcePositiveContinuumCost T (crossoverClosedTangentStatePath (k+1) (l n) u)|}) atTop (𝓝 0) := by
  intro μ
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let Y (n : ℕ) := crossoverClosedTangentStatePath (k+1) (l n)
  let ν (n : ℕ) := (A n).map (Y n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have ht := isTightMeasureSet_of_isCompact_closure (hQ.isCompact_insert_range).closure
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  have hp' : 0 < p/4 := by positivity
  obtain ⟨K,hK,hKtail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (p/4)) (ENNReal.ofReal_pos.mpr hp')
  have hYtail (n : ℕ) : (μ n).real {u | Y n u ∉ K} ≤ p/4 := by
    have hMeas := measurable_crossoverClosedTangentStatePath (k+1) (l n)
    change ((μ n) (Y n ⁻¹' Kᶜ)).toReal ≤ _
    rw [← Measure.map_apply hMeas hK.isClosed.measurableSet.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hKtail (ν n : Measure X[k+1]) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal hp'.le)
  obtain ⟨B,hB,hTube⟩ := exists_crossoverSourcePositive_anchoredPrefix_tube q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hp'
  obtain ⟨r,hr,hDet⟩ := exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact K hK T hB hε
  have hR := tendsto_measureReal_crossoverSourcePositive_cubicTail q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin zero_lt_one hr
  filter_upwards [hL.eventually hDet,hTube,hR.eventually_le_const hp'] with n hDetN hTubeN hRN
  let E : Set U[k+1,l n] := {u | Y n u ∉ K}
  let F : Set U[k+1,l n] := {u | ∃ i, B < ‖ginibreFrameAnchoredPrefix u i‖ ∨ B < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖}
  let s (u : U[k+1,l n]) (i : Fin (l n+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
  let e := finRotate (l n+1)
  let G : Set U[k+1,l n] := {u | (∃ i, r < s u i) ∨ (1:ℝ) < ∑ i, (s u i+s u (e i)+s u (e.symm i))^3}
  calc
    _ ≤ (μ n).real ((E∪F)∪G) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro u hu
      by_contra h
      have hK' : Y n u ∈ K := by by_contra hh; exact h (Or.inl (Or.inl hh))
      have hG : ∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inl (Or.inr ⟨i,Or.inl hi⟩))
      have hGi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inl (Or.inr ⟨i,Or.inr hi⟩))
      have hs : ∀ i, s u i ≤ r := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inr (Or.inl ⟨i,hi⟩))
      exact (not_lt_of_ge (hDetN (hW n) u hK' hG hGi hs)) hu
    _ ≤ (μ n).real E+(μ n).real F+(μ n).real G :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < p := by
      have hE : (μ n).real E ≤ p/4 := hYtail n
      change (μ n).real F ≤ p/4 at hTubeN
      change (μ n).real G ≤ p/4 at hRN
      linarith only [hE,hTubeN,hRN,hp]

end NHBandPoisson
