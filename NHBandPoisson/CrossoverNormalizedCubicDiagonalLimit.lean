module

public import NHBandPoisson.CrossoverFilteredCubicDiagonalLimit
public import NHBandPoisson.CrossoverNormalizedCubicShearReplacement

/-! The cubic diagonal error transfers from independent filtered
innovations to the actual coupled frame and then to its weighted law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "C[" k "]" => GinibreHermitianComponent (k+1)
local notation "A[" k "]" => Fin 2 × C[k]
local notation "B[" k "]" => (Fin 3 → A[k]) × (Fin 3 → Fin 2)
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k+1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n (k+1)

def crossoverStandardizedFreeDriverFrame {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (s : ℝ) (p : P[n,k]) : F[k,n+1] :=
  s • (crossoverHierarchicalFrameDriverReadout K (k+1) p).2

theorem measurable_crossoverStandardizedFreeDriverFrame {n k : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (s : ℝ) :
    Measurable (crossoverStandardizedFreeDriverFrame (k := k) K s) :=
  (continuous_const_smul s).measurable.comp
    (measurable_crossoverHierarchicalFrameDriverReadout K (k+1)).snd

theorem measurable_crossoverFrameCubicDiagonalError {k L : ℕ} (q : ℝ) (v : Fin 2 → Fin 2 → ℝ) :
    Measurable (crossoverFrameCubicDiagonalError (k := k) (L := L) q v) := by
  have hY (i : Fin L) (a : A[k]) : Measurable (fun y : F[k,L] ↦ crossoverCubicLocalComponent y i a) :=
    (measurable_crossoverFrameComplexComponent a.2).comp
      (measurable_pi_apply (crossoverFrameAdjacentSitePerm L a.1 i))
  have hM (a : C[k]) : Measurable (fun y : F[k,L] ↦ crossoverCubicDiagonalMean y a) := by
    rcases a with a | a
    · change Measurable (fun y : F[k,L] ↦ ((∑ j, (y j).1 a) / (L : ℝ) : ℝ) : F[k,L] → ℂ)
      exact Complex.continuous_ofReal.measurable.comp ((Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply a).comp (measurable_pi_apply j).fst).div_const _)
    · exact measurable_const
  unfold crossoverFrameCubicDiagonalError
  apply Finset.measurable_fun_sum
  intro b _
  split_ifs with hb
  · apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    unfold crossoverCubicMeanError
    fun_prop (disch := first | exact hY _ _ | exact hM _)
  · exact measurable_const

theorem map_crossoverStandardizedFreeDriverFrame_eq_fullFilter {k n : ℕ} {q δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (hn : 1 ≤ n) :
    (crossoverHierarchicalFrameDriverLaw n q W (k+1)).map
      (crossoverStandardizedFreeDriverFrame (ginibreCyclicComplexRowCovariance n q W) (Real.sqrt W)) =
    (Measure.pi (fun _ : Fin (n+1) × C[k] ↦ gaussianReal 0 1)).map
      (crossoverFilteredFrameField (Finset.range (n+1)) (crossoverScalarARWeight q (n+1))) := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let R := crossoverHierarchicalFrameDriverReadout K (k+1)
  let S : F[k,n+1] → F[k,n+1] := fun x ↦ Real.sqrt W • x
  have hR : Measurable R := measurable_crossoverHierarchicalFrameDriverReadout K (k+1)
  have hS : Measurable S := (continuous_const_smul _).measurable
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let μ := crossoverHierarchicalFrameDriverLaw n q W (k+1)
  have hRM : μ.map R = crossoverHierarchicalFrameCoupling n q W (k+1) :=
    map_crossoverHierarchicalFrameDriverReadout n q W hK (k+1)
  change μ.map (S ∘ Prod.snd ∘ R) = _
  rw [← Measure.map_map hS (measurable_snd.comp hR), ← Measure.map_map measurable_snd hR, hRM]
  exact map_standardized_crossoverUnrestrictedFrame_eq_fullFilter hq hδ hδ' hBulk hW (by omega)

set_option maxHeartbeats 7200000 in
theorem tendsto_measure_crossoverNormalizedDriverCubicDiagonalError
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let K n := ginibreCyclicComplexRowCovariance (l n) (q n) (W n)
    let s n := Real.sqrt (W n)
    let v n := crossoverCubicAdjacentCovariance (q n) (l n + 1)
    Tendsto (fun n ↦ crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n) {p |
      ε ≤ ‖crossoverFrameCubicDiagonalError (q n) (v n)
        (crossoverStandardizedFreeDriverFrame (K n) (s n) p) / (s n : ℂ)‖}) atTop (𝓝 0) := by
  intro K s v
  let D (n : ℕ) := crossoverStandardizedFreeDriverFrame (k := k) (K n) (s n)
  let A (n : ℕ) : Set F[k,l n+1] := {y | ε ≤ ‖crossoverFrameCubicDiagonalError (q n) (v n) y / (s n : ℂ)‖}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const
    ((measurable_crossoverFrameCubicDiagonalError (q n) (v n)).div_const _).norm
  have hD (n : ℕ) : Measurable (D n) := measurable_crossoverStandardizedFreeDriverFrame _ _
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hWide
  let P (n : ℕ) := D n ⁻¹' A n
  change Tendsto (fun n ↦ crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n) (P n))
    atTop (𝓝 0)
  refine tendsto_crossoverNormalizedQuadraticDriverLaw_event_zero q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hL W hW hτ hRatio k hFin P (fun n ↦ (hA n).preimage (hD n)) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  apply (tendsto_add_atTop_iff_nat N).mp
  have hShift : Tendsto (fun n : ℕ ↦ n+N) atTop atTop := (tendsto_add_atTop_iff_nat N).2 tendsto_id
  have hF := tendsto_measure_crossoverFilteredFrameCubicDiagonalError k
    (fun n ↦ l (n+N)) (fun n ↦ hN (n+N) (by omega)) (fun n ↦ q (n+N)) (fun n ↦ s (n+N))
    hδ hδ' (fun n ↦ hq (n+N)) (fun n ↦ hBulk (n+N)) (hs.comp hShift) hε
  refine hF.congr fun n ↦ ?_
  let m := n+N
  let F := crossoverFilteredFrameField (k := k) (L := l m+1) (Finset.range (l m+1))
    (crossoverScalarARWeight (q m) (l m+1))
  have hFM : Measurable F :=
    (measurable_crossoverFrameFromGaussianComponents (k+1) (l m+1)).comp
      (measurable_crossoverFilteredCoordinateFamily (Finset.range (l m+1)) (crossoverScalarARWeight (q m) (l m+1)))
  let μ := crossoverHierarchicalFrameDriverLaw (l m) (q m) (W m) (k+1)
  let ν := Measure.pi (fun _ : Fin (l m+1) × C[k] ↦ gaussianReal 0 1)
  change ν (F ⁻¹' A m) = μ (D m ⁻¹' A m)
  rw [← Measure.map_apply hFM (hA m), ← Measure.map_apply (hD m) (hA m)]
  have hm : 1 ≤ l m := hN m (by omega)
  exact congrArg (fun θ : Measure F[k,l m+1] ↦ θ (A m))
    (map_crossoverStandardizedFreeDriverFrame_eq_fullFilter (hq m) hδ hδ' (hBulk m) (hW m) hm).symm

end NHBandPoisson
