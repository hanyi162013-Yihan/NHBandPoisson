module

public import NHBandPoisson.CrossoverQuadraticClosedFrameMoments
public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit
public import NHBandPoisson.CrossoverFrameChartFifthProbability

/-! Under the normalized positive quadratic reference, the fifth-order
error of the true closed logarithmic-frame action vanishes in probability
at the critical width scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)
local notation "X[" k "," l "]" => Fin (l + 1) → HermitianMatrixCoordinates (k + 1)

def crossoverStandardizedClosedFrame (k l : ℕ) (W : ℝ) (u : U[k,l]) : X[k,l] :=
  fun i ↦ Real.sqrt W • ginibreFrameClosedTangentField u i

theorem measurable_crossoverStandardizedClosedFrame (k l : ℕ) (W : ℝ) :
    Measurable (crossoverStandardizedClosedFrame k l W) := by
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun u : U[k,l] ↦ ginibreFrameClosedTangentField u i) :=
    (measurable_pi_apply i).comp measurable_ginibreFrameClosedTangentField
  have hc : Continuous (fun x : HermitianMatrixCoordinates (k + 1) ↦ Real.sqrt W • x) :=
    continuous_const_smul (Real.sqrt W)
  exact hc.measurable.comp hm

def crossoverStandardizedClosedFrameLaw (k l : ℕ) (q W : ℝ)
    (hFin : ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤) :
    ProbabilityMeasure X[k,l] :=
  (crossoverQuadraticFrameArrayMeasure k l q W hFin).normalize.map
    (crossoverStandardizedClosedFrame k l W)

theorem lintegral_crossoverStandardizedClosedFrameLaw_pair_fifth_le
    (k l : ℕ) (q W : ℝ) (hFin : ginibreFrameQuadraticTangentMeasure k l q W univ < ⊤)
    {m : ℝ≥0} (hm : 0 < m)
    (hMass : m ≤ (crossoverQuadraticFrameArrayMeasure k l q W hFin).mass)
    (i j : Fin (l + 1)) {C : ℝ≥0∞}
    (hMoment : (∫⁻ u, ENNReal.ofReal (‖Real.sqrt W • (ginibreFrameClosedTangentField u i,
      ginibreFrameClosedTangentField u j)‖ ^ 5) ∂ginibreFrameQuadraticTangentMeasure k l q W) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (‖(x i, x j)‖ ^ 5)
      ∂(crossoverStandardizedClosedFrameLaw k l q W hFin : Measure X[k,l])) ≤
      (↑(m⁻¹) : ℝ≥0∞) * C := by
  let A := crossoverQuadraticFrameArrayMeasure k l q W hFin
  let f (x : X[k,l]) := ENNReal.ofReal (‖(x i, x j)‖ ^ 5)
  have hNorm : Continuous (fun p : HermitianMatrixCoordinates (k + 1) ×
      HermitianMatrixCoordinates (k + 1) ↦ ‖p‖ ^ 5) := continuous_norm.pow 5
  have hf : Measurable f :=
    (hNorm.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).ennreal_ofReal
  change (∫⁻ x, f x ∂(A.normalize : Measure U[k,l]).map (crossoverStandardizedClosedFrame k l W)) ≤ _
  rw [lintegral_map hf (measurable_crossoverStandardizedClosedFrame k l W),
    A.toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W hFin),
    lintegral_smul_measure]
  change (↑(A.mass⁻¹) : ℝ≥0∞) * _ ≤ _
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr (inv_anti₀ hm hMass)) hMoment

set_option maxHeartbeats 12000000 in
theorem tendsto_measureReal_crossoverQuadraticFrameTaylorError
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop)
    (hτ : 0 < τ) (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (next : ∀ n, Equiv.Perm (Fin (l n + 1))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (crossoverStandardizedClosedFrameLaw k (l n) (q n) (W n) (hFin n) : Measure X[k,l n]).real
        {x | ε < W n * |crossoverCyclicFrameTaylorError (q n) (next n) x (Real.sqrt (W n))⁻¹|})
        atTop (𝓝 0) := by
  obtain ⟨A, hA, hLimit⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₀'
    hδ hδ' hq hBulk hQL l hL W hW hτ hRatio k
  have hPos : 0 < A.mass := pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff A).mpr hA)
  obtain ⟨m, hm, hmA⟩ := exists_between hPos
  have hMassLim : Tendsto (fun n ↦ (crossoverQuadraticFrameArrayMeasure k (l n) (q n)
      (W n) (hFin n)).mass) atTop (𝓝 A.mass) := by
    simpa only [Function.comp_def, crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hLimit hFin).1
  have hMass := hMassLim.eventually_const_le hmA
  have hRat := hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)
  obtain ⟨C, hC, hMom⟩ :=
    exists_lintegral_crossoverQuadraticClosedFramePairFifth_le (H := τ + 1) hδ hδ' k
  let D : ℝ≥0∞ := (↑(m⁻¹) : ℝ≥0∞) * C
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hC
  apply tendsto_measureReal_crossoverCyclicFrameTaylorError (fun n ↦ l n + 1) W q hWinf
    (Eventually.of_forall fun n ↦ ⟨hq n, (hBulk n).trans (by linarith)⟩)
    next (fun n ↦ crossoverStandardizedClosedFrameLaw k (l n) (q n) (W n) (hFin n))
    (A := τ + 1) (B := D.toReal) ENNReal.toReal_nonneg hε
  · filter_upwards [hRat] with n hn
    exact (div_le_iff₀ (hW n)).mp (by exact_mod_cast hn)
  · filter_upwards [hMass, hRat] with n hMn hRn
    intro i
    let ν : Measure X[k,l n] := crossoverStandardizedClosedFrameLaw k (l n) (q n) (W n) (hFin n)
    let f (x : X[k,l n]) := ‖(x i, x (next n i))‖ ^ 5
    have hNorm : Continuous (fun p : HermitianMatrixCoordinates (k + 1) ×
        HermitianMatrixCoordinates (k + 1) ↦ ‖p‖ ^ 5) := continuous_norm.pow 5
    have hf : Measurable f :=
      hNorm.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (next n i)))
    have hNonneg : 0 ≤ᵐ[ν] f := ae_of_all _ fun _ ↦ by positivity
    have hBound : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ D :=
      lintegral_crossoverStandardizedClosedFrameLaw_pair_fifth_le k (l n) (q n) (W n)
        (hFin n) hm hMn i (next n i) (hMom (l n) (hq n) (hBulk n) (hW n) hRn i (next n i))
    have hI : Integrable f ν :=
      ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hNonneg).mpr
        (hBound.trans_lt (lt_top_iff_ne_top.mpr hD))⟩
    refine ⟨hI, ?_⟩
    change (∫ x, f x ∂ν) ≤ D.toReal
    have hM := ENNReal.toReal_mono hD hBound
    rw [← ofReal_integral_eq_lintegral_ofReal hI hNonneg,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)] at hM
    exact hM

end NHBandPoisson
