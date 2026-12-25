module

public import NHBandPoisson.CrossoverRankTwoPinLimit
public import NHBandPoisson.CrossoverSourcePositiveActualCost
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! Under the normalized quadratic frame law the conditional unnormalized
positive pin densities approach the continuum pin densities in probability
in the L¹ norm on the entire complex plane. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator ENNReal NNReal

namespace NHBandPoisson

local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverRankTwoSchurPinError {l : ℕ} (W : ℝ) (v : U[l]) (z w : ℂ) : ℝ :=
  ∫ u : ℂ, |Real.exp (-crossoverSourcePositiveFiniteCost W !![z,u;0,w] v) -
    Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] (crossoverClosedTangentStatePath 2 l v))|

private theorem integrable_schurPin_of_square {E : ℂ → ℝ} {A : ℝ} (hA : 0 < A)
    (c : ℝ) (d : ℂ) (h : ∀ u, E u = c + A*Complex.normSq (u+d)) :
    Integrable (fun u ↦ Real.exp (-E u)) := by
  by_contra hn
  have hI := integral_undef hn
  rw [integral_exp_neg_schurPin_of_square hA c d E h] at hI
  exact (mul_pos (Real.exp_pos _) (div_pos Real.pi_pos hA)).ne' hI

private theorem integrable_framePin (x : X) (z w : ℂ) :
    Integrable (fun u ↦ Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)) := by
  obtain ⟨A,m,V,hA,_,hE,_⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
  exact integrable_schurPin_of_square hA _ _ (hE z w)

private theorem tendsto_pinError_regular
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (v : ∀ n, U[l n]) {x : X}
    (hx : Tendsto (fun n ↦ crossoverClosedTangentStatePath 2 (l n) (v n)) atTop (𝓝 x))
    {B : ℝ} (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, ∀ i, ‖ginibreFrameAnchoredPrefix (v n) i‖ ≤ B ∧
      ‖(ginibreFrameAnchoredPrefix (v n) i)⁻¹‖ ≤ B)
    (hs : ∀ r > 0, ∀ᶠ n in atTop, ∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (v n) i) ≤ r)
    (z w : ℂ) : Tendsto (fun n ↦ crossoverRankTwoSchurPinError (W n) (v n) z w) atTop (𝓝 0) := by
  let Y n := crossoverClosedTangentStatePath 2 (l n) (v n)
  let p n (u : ℂ) := Real.exp (-crossoverSourcePositiveFiniteCost (W n) !![z,u;0,w] (v n))
  let q (y : X) (u : ℂ) := Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] y)
  have hForm (y : X) : ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u : ℂ,
      crossoverSourcePositiveContinuumCost !![z,u;0,w] y = c + A*Complex.normSq (u+d) := by
    obtain ⟨A,m,V,hA,_,hE,_⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo y
    exact ⟨A,hA,_,_,hE z w⟩
  have hQ : Tendsto (fun n ↦ ∫ u, |q (Y n) u - q x u|) atTop (𝓝 0) :=
    tendsto_integral_abs_schurPin_sub_of_cost _ _ (fun n ↦ hForm (Y n)) (hForm x) fun u ↦
      (continuous_crossoverSourcePositiveContinuumCost !![z,u;0,w]).continuousAt.tendsto.comp hx
  have hP := tendsto_integral_abs_crossoverRankTwoSchurPin_regular l hL W hW v x hx hB hp hs z w
  change Tendsto (fun n ↦ ∫ u, |p n u - q x u|) atTop (𝓝 0) at hP
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hP.add hQ) (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  intro n
  obtain ⟨A,a,b,hA,hE⟩ := exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian (hW n) (v n)
  have hIp : Integrable (p n) := integrable_schurPin_of_square hA _ _ ((hE z w).1)
  have hIx : Integrable (q x) := integrable_framePin x z w
  have hIy : Integrable (q (Y n)) := integrable_framePin (Y n) z w
  change (∫ u, |p n u - q (Y n) u|) ≤ (∫ u, |p n u - q x u|) + ∫ u, |q (Y n) u - q x u|
  rw [← integral_add (f := fun u ↦ |p n u - q x u|) (g := fun u ↦ |q (Y n) u - q x u|)
    (hIp.sub hIx).abs (hIy.sub hIx).abs]
  apply integral_mono (hIp.sub hIy).abs ((hIp.sub hIx).abs.add (hIy.sub hIx).abs)
  intro u
  change |p n u - q (Y n) u| ≤ |p n u - q x u| + |q (Y n) u - q x u|
  simpa only [abs_sub_comm (q x u) (q (Y n) u)] using abs_sub_le (p n u) (q x u) (q (Y n) u)

private theorem exists_eventually_pinError_le_on_compact
    (K : Set X) (hK : IsCompact K) (z w : ℂ) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ l in atTop, ∀ {W : ℝ}, 0 < W → ∀ v : U[l],
      crossoverClosedTangentStatePath 2 l v ∈ K →
      (∀ i, ‖ginibreFrameAnchoredPrefix v i‖ ≤ B) → (∀ i, ‖(ginibreFrameAnchoredPrefix v i)⁻¹‖ ≤ B) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField v i) ≤ r) →
        crossoverRankTwoSchurPinError W v z w ≤ ε := by
  by_contra! h
  let r (n : ℕ) : ℝ := 1/(n+1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hChoose n := (frequently_atTop.mp (h (r n) (hr n))) n
  choose l hl W hW v hv hp hi hs hBad using hChoose
  have hL : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  obtain ⟨x,_,φ,hφ,hx⟩ := hK.tendsto_subseq hv
  have hρ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLimit := tendsto_pinError_regular (l ∘ φ) (hL.comp hφ.tendsto_atTop)
    (W ∘ φ) (fun n ↦ hW (φ n)) (fun n ↦ v (φ n)) hx hB
    (.of_forall fun n i ↦ ⟨hp (φ n) i, hi (φ n) i⟩)
    (fun a ha ↦ ((hρ.comp hφ.tendsto_atTop).eventually_le_const ha).mono
      fun n hn i ↦ (hs (φ n) i).trans hn) z w
  obtain ⟨n,hn⟩ := (hLimit.eventually_le_const hε).exists
  exact (hBad (φ n)).not_ge hn

set_option maxHeartbeats 6600000 in
theorem tendsto_measureReal_crossoverRankTwoSchurPinError_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure 1 (l n) (q n) (W n) univ < ⊤)
    (z w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[l n])
    Tendsto (fun n ↦ (μ n).real {u | ε < crossoverRankTwoSchurPinError (W n) u z w}) atTop (𝓝 0) := by
  intro μ
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure 1 (l n) (q n) (W n) (hFin n)).normalize
  let Y (n : ℕ) := crossoverClosedTangentStatePath 2 (l n)
  let ν (n : ℕ) := (A n).map (Y n)
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[l n]))
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  have ht := isTightMeasureSet_of_isCompact_closure (hQ.isCompact_insert_range).closure
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  have hp' : 0 < p/4 := by positivity
  obtain ⟨K,hK,hKtail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (p/4)) (ENNReal.ofReal_pos.mpr hp')
  have hYtail (n : ℕ) : (μ n).real {u | Y n u ∉ K} ≤ p/4 := by
    have hMeas := measurable_crossoverClosedTangentStatePath 2 (l n)
    change ((μ n) (Y n ⁻¹' Kᶜ)).toReal ≤ _
    rw [← Measure.map_apply hMeas hK.isClosed.measurableSet.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hKtail (ν n : Measure X) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal hp'.le)
  obtain ⟨B,hB,hTube⟩ := exists_crossoverSourcePositive_anchoredPrefix_tube q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio 1 hFin hp'
  obtain ⟨r,hr,hDet⟩ := exists_eventually_pinError_le_on_compact K hK z w hB hε
  have hR := tendsto_measureReal_crossoverSourcePositive_cubicTail q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio 1 hFin zero_lt_one hr
  filter_upwards [hL.eventually hDet,hTube,hR.eventually_le_const hp'] with n hDetN hTubeN hRN
  let E : Set U[l n] := {u | Y n u ∉ K}
  let F : Set U[l n] := {u | ∃ i, B < ‖ginibreFrameAnchoredPrefix u i‖ ∨ B < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖}
  let s (u : U[l n]) (i : Fin (l n+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
  let e := finRotate (l n+1)
  let G : Set U[l n] := {u | (∃ i, r < s u i) ∨ (1:ℝ) < ∑ i, (s u i+s u (e i)+s u (e.symm i))^3}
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

/-- The nonlinear normalized positive-frame law at finite width admits the
same rank-two Schur pin replacement over the entire pin plane. -/
theorem tendsto_trueFrame_crossoverRankTwoSchurPinError_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0 < W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (z w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)
      {v | ε < crossoverRankTwoSchurPinError (W n) v z w}) atTop (𝓝 0) := by
  have hw n : 0 < (W n:ℝ) := by exact_mod_cast hW n
  let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top 1 (l n) hδ hδ' (hq n) (hBulk n) (hw n)
  apply tendsto_ginibreFrameNormalizedTrueTangentMeasure_of_quadratic_null 1 q hq₀ hδ hδ'
    hq hBulk hQL l W hL hW hWide hτ hRatio hFin
  exact tendsto_measureReal_crossoverRankTwoSchurPinError_gt q hq₀ hδ hδ' hq hBulk hQL l hL
    (fun n ↦ (W n:ℝ)) hw hWide hτ hRatio hFin z w hε

end NHBandPoisson
