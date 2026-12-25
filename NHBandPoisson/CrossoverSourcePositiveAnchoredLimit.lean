module

public import NHBandPoisson.CrossoverSourcePositiveAnchoredCross
public import NHBandPoisson.CrossoverSourcePositiveCubicTail

/-! The actual anchored Gram cross quadratic is asymptotically scalar
at critical width under the normalized positive reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "S[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 5500000 in
theorem exists_crossoverSourcePositive_anchoredPrefix_tube
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {p : ℝ} (hp : 0 < p) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    ∃ B > 0, ∀ᶠ n in atTop, (μ n).real {u | ∃ i,
      B < ‖ginibreFrameAnchoredPrefix u i‖ ∨ B < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖} ≤ p := by
  intro μ
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let T (n : ℕ) := crossoverClosedTangentStatePath (k+1) (l n)
  let ν (n : ℕ) := (A n).map (T n)
  let J := crossoverSourcePositivePrefixPath (k+1)
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have hc : IsCompact (insert Q (range ν)) := hQ.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure hc.closure
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp)
  let f (v : S[k+1] × unitInterval) := J v.1 v.2
  have hf : Continuous f := (continuous_crossoverSourcePositivePrefixPath _).comp continuous_fst |>.eval continuous_snd
  have hfi : Continuous (fun v ↦ (f v)⁻¹) := continuous_iff_continuousAt.mpr fun v ↦ by
    have hD := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_crossoverSourcePositivePrefixPath (k+1) v.1 v.2)
    apply (continuousAt_matrix_inv (f v) ?_).comp (f := f) hf.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hD.ne_zero
  let N (v : S[k+1] × unitInterval) := max ‖f v‖ ‖(f v)⁻¹‖
  have hN : Continuous N := continuous_max.comp (hf.norm.prodMk hfi.norm)
  obtain ⟨B,hB⟩ := ((hK.prod isCompact_univ).image hN).bddAbove
  let D := max B 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D,hD,.of_forall fun n ↦ ?_⟩
  have hSub : {u | ∃ i, D < ‖ginibreFrameAnchoredPrefix u i‖ ∨ D < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖} ⊆
      (T n) ⁻¹' Kᶜ := by
    rintro u ⟨i,hi⟩ hu
    have hh : J (T n u) (crossoverGridEndpoint (l n) i.castSucc) = ginibreFrameAnchoredPrefix u i :=
      crossoverPositiveShearPathWeight_closedTangentState_at_grid _ _ _ _
    have hb := (hB (mem_image_of_mem N (show (T n u,crossoverGridEndpoint (l n) i.castSucc) ∈ K ×ˢ univ
      from ⟨hu,mem_univ _⟩))).trans (le_max_left B 1)
    change max ‖J (T n u) (crossoverGridEndpoint (l n) i.castSucc)‖
      ‖(J (T n u) (crossoverGridEndpoint (l n) i.castSucc))⁻¹‖ ≤ D at hb
    rw [hh] at hb
    exact hi.elim (not_lt_of_ge ((le_max_left _ _).trans hb)) (not_lt_of_ge ((le_max_right _ _).trans hb))
  have hUpper := (measure_mono (μ := μ n) hSub).trans (show (μ n) (T n ⁻¹' Kᶜ) ≤ ENNReal.ofReal p by
    rw [← Measure.map_apply (measurable_crossoverClosedTangentStatePath _ _) hK.isClosed.measurableSet.compl]
    exact hTail (ν n : Measure S[k+1]) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper).trans_eq (ENNReal.toReal_ofReal hp.le)

set_option maxHeartbeats 6700000 in
theorem tendsto_measureReal_crossoverSourcePositive_anchoredCross_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let c (n : ℕ) := (((l n+1 : ℝ)/W n : ℝ) : ℂ) * crossoverSourcePositiveRingScalar (k+1) (l n) (q n)
    Tendsto (fun n ↦ (μ n).real {u | ε < ‖crossoverRingFrameCrossQuadratic (finRotate (l n+1))
      (ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u)) - c n • (1:M[k+1])‖}) atTop (𝓝 0) := by
  intro μ c
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  have hp' : 0 < p/4 := by positivity
  obtain ⟨B,hB,hTube⟩ := exists_crossoverSourcePositive_anchoredPrefix_tube q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hp'
  let α := ε/(2*(τ+1))
  let β := ε/(2600*B^2)
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hT := tendsto_measureReal_crossoverSourcePositive_tangentRingCentered_gt q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hα
  have hC := tendsto_measureReal_crossoverSourcePositive_cubicTail q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hβ (by norm_num : (0:ℝ) < 1/160)
  filter_upwards [hTube,hT.eventually_le_const hp',hC.eventually_le_const hp',
    hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hTubeN hTN hCN hRN
  let e := finRotate (l n+1)
  let s (u : U[k+1,l n]) (i : Fin (l n+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
  let E : Set U[k+1,l n] := {u | ∃ i, B < ‖ginibreFrameAnchoredPrefix u i‖ ∨ B < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖}
  let F : Set U[k+1,l n] := {u | α < ‖crossoverSourcePositiveTangentRingCentered (q n) (W n) u‖}
  let G : Set U[k+1,l n] := {u | (∃ i, (1/160:ℝ) < s u i) ∨ β < ∑ i, (s u i+s u (e i)+s u (e.symm i))^3}
  calc
    _ ≤ (μ n).real ((E ∪ F) ∪ G) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro u hu
      by_contra h
      have hF : ∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B := fun i ↦
        le_of_not_gt fun hi ↦ h (Or.inl (Or.inl ⟨i,Or.inl hi⟩))
      have hFi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B := fun i ↦
        le_of_not_gt fun hi ↦ h (Or.inl (Or.inl ⟨i,Or.inr hi⟩))
      have hSmall : ∀ i, s u i ≤ 1/160 := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inr (Or.inl ⟨i,hi⟩))
      have ha : ‖crossoverSourcePositiveTangentRingCentered (q n) (W n) u‖ ≤ α :=
        le_of_not_gt fun ha ↦ h (Or.inl (Or.inr ha))
      have hb : ∑ i, (s u i+s u (e i)+s u (e.symm i))^3 ≤ β := le_of_not_gt fun hb ↦ h (Or.inr (Or.inr hb))
      have hBound := norm_crossoverSourcePositive_anchoredCross_sub_le (q n) (W n) (hW n) u hB.le hF hFi hSmall
      have hErr : ‖crossoverRingFrameCrossQuadratic e (ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u)) -
          c n • (1:M[k+1])‖ ≤ ε := by
        refine hBound.trans ((add_le_add (mul_le_mul hRN ha (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_)
        unfold α β
        field_simp [hB.ne',show τ+1 ≠ 0 by positivity]
        ring
      exact (not_lt_of_ge hErr) hu
    _ ≤ (μ n).real E + (μ n).real F + (μ n).real G :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < p := by
      change (μ n).real E ≤ p/4 at hTubeN
      change (μ n).real F ≤ p/4 at hTN
      change (μ n).real G ≤ p/4 at hCN
      linarith only [hTubeN,hTN,hCN,hp]

end NHBandPoisson
