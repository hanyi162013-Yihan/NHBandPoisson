module

public import NHBandPoisson.CrossoverUnrestrictedFrameFilterLaw
public import NHBandPoisson.CrossoverFrameFilteredTaylorVariance
public import NHBandPoisson.CrossoverQuarticLocalMemLp
public import NHBandPoisson.CrossoverCoupledFramePairMoments

/-! The unrestricted quartic sum concentrates around its exact
filtered Gaussian mean when divided by the width. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates (k + 1)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

def crossoverUnrestrictedQuarticMean (k L : ℕ) (q : ℝ) : ℝ :=
  crossoverFilteredFrameTaylorMean k L 4 q (Finset.range L) (crossoverScalarARWeight q L)

theorem memLp_crossoverQuarticCoupledFields_eventually
    (q W : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hW : ∀ n, 0 < W n)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (k : ℕ) :
    ∀ᶠ n in atTop,
      let μ := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)
      MemLp (fun z : U[k,l n] ↦ crossoverCyclicFrameTaylorCoefficient (q n) 4
        (Real.sqrt (W n) • ginibreFrameCloseCoordinates z.1)) 2 μ ∧
      MemLp (fun z : U[k,l n] ↦ crossoverCyclicFrameTaylorCoefficient (q n) 4
        (Real.sqrt (W n) • z.2)) 2 μ := by
  obtain ⟨B, _, hMom⟩ := exists_integral_crossoverCoupledFramePairPow_le hδ hδ' (k + 1) 8 (by decide)
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  let c := Real.sqrt (W n)
  let L := l n + 1
  have hc : Measurable (fun x : F[k,L] ↦ c • x) := (continuous_const_smul c).measurable
  have hX : Measurable (fun z : U[k,l n] ↦ c • ginibreFrameCloseCoordinates z.1) :=
    hc.comp (measurable_ginibreFrameCloseCoordinates.comp measurable_fst)
  have hY : Measurable (fun z : U[k,l n] ↦ c • z.2) := hc.comp measurable_snd
  exact ⟨memLp_crossoverCyclicFrameQuartic_of_pair_eighth _ _ _ hX
      (fun i ↦ (hMom hn (hq n) (hBulk n) (hW n) i ((finRotate L).symm i)).1),
    memLp_crossoverCyclicFrameQuartic_of_pair_eighth _ _ _ hY
      (fun i ↦ (hMom hn (hq n) (hBulk n) (hW n) i ((finRotate L).symm i)).2.1)⟩

set_option maxHeartbeats 7800000 in
theorem tendsto_integral_sq_crossoverUnrestrictedQuartic_centered_zero
    (q W : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ)) (k : ℕ) :
    Tendsto (fun n ↦ ∫ z : U[k,l n],
      ((crossoverCyclicFrameTaylorCoefficient (q n) 4 (Real.sqrt (W n) • z.2) -
        crossoverUnrestrictedQuarticMean k (l n + 1) (q n)) / W n) ^ 2
      ∂crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)) atTop (𝓝 0) := by
  let I := Fin 2 × GinibreHermitianComponent (k + 1)
  let C := ∑ r : Fin 4 → I, (|crossoverFrameTaylorCoordinateCoefficient k 4 0 r| +
    |crossoverFrameTaylorCoordinateCoefficient k 4 1 r|)
  let B := 12 / δ ^ 2
  let D := crossoverCyclicMonomialVarianceBound 4 * (C * B ^ 4) ^ 2
  have hU : Tendsto (fun n ↦ (l n + 1 : ℝ) / (W n) ^ 2 * D) atTop (𝓝 0) := by
    have h := (hRatio.mul (tendsto_inv_atTop_zero.comp hWinf)).const_mul D
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  let L := l n + 1
  let s := Real.sqrt (W n)
  let w := crossoverScalarARWeight (q n) L
  let c := crossoverUnrestrictedQuarticMean k L (q n)
  let f (x : F[k,L]) := (crossoverCyclicFrameTaylorCoefficient (q n) 4 x - c) ^ 2
  let μ := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)
  have hm : Measurable f := ((continuous_crossoverCyclicFrameTaylorQuartic (q n)).sub continuous_const).pow 2 |>.measurable
  have hScale : Measurable (fun x : F[k,L] ↦ s • x) := (continuous_const_smul s).measurable
  have hLe : 2 ≤ l n + 1 := by omega
  have hMeasure := map_standardized_crossoverUnrestrictedFrame_eq_fullFilter (k := k)
    (hq n) hδ hδ' (hBulk n) (hW n) hLe
  have hMap : (∫ z : U[k,l n], f (s • z.2) ∂μ) =
      ∫ z : Fin L × GinibreHermitianComponent (k + 1) → ℝ,
        f (crossoverFilteredFrameField (Finset.range L) w z)
        ∂Measure.pi (fun _ : Fin L × GinibreHermitianComponent (k + 1) ↦ gaussianReal 0 1) := by
    have hG : Measurable (crossoverFilteredFrameField (k := k) (L := L) (Finset.range L) w) := by
      apply Measurable.of_eval
      intro i
      unfold crossoverFilteredFrameField ginibreHermitianTangentOfComponents
      have h (p : GinibreHermitianComponent (k + 1)) :
          Measurable (fun z : Fin L × GinibreHermitianComponent (k + 1) → ℝ ↦
            crossoverFilteredCoordinate (finRotate L).symm (Finset.range L) w z i p) := by
        unfold crossoverFilteredCoordinate crossoverFilteredInnovation
        fun_prop
      exact (Measurable.of_eval fun j ↦ h (.inl j)).prodMk (Measurable.of_eval fun j ↦
        Complex.equivRealProdCLM.symm.continuous.measurable.comp
          (((h (.inr (.inl j))).div_const _).prodMk ((h (.inr (.inr j))).div_const _)))
    have hS : Measurable (fun z : U[k,l n] ↦ s • z.2) := hScale.comp measurable_snd
    rw [← integral_map_of_stronglyMeasurable hS hm.stronglyMeasurable,
      ← integral_map_of_stronglyMeasurable hG hm.stronglyMeasurable]
    change (∫ x, f x ∂μ.map ((fun x : F[k,L] ↦ s • x) ∘ Prod.snd)) = _
    rw [← Measure.map_map hScale measurable_snd, hMeasure]
  have hC : (∑ r : Fin 4 → I, |crossoverFrameTaylorCoordinateCoefficient k 4 (q n) r|) ≤ C :=
    sum_abs_crossoverFrameTaylorCoordinateCoefficient_le k 4 (hq n) ((hBulk n).trans (by linarith))
  have hWgt : (∑ j ∈ Finset.range L, |w j|) ≤ B := by
    have h := sum_abs_crossoverScalarARWeight_tail_le (hq n) hδ hδ' (hBulk n)
      (Nat.succ_pos (l n)) (Nat.zero_le L)
    simpa only [Nat.Ico_zero_eq_range, pow_zero, mul_one] using h
  have hVar := integral_sq_crossoverFilteredFrameTaylor_sub_mean_le (k := k) (L := L) (j := 4)
    (by decide) (q n) (Finset.range L) w
  have hM : (∫ z : U[k,l n], f (s • z.2) ∂μ) ≤ (L : ℝ) * D := by
    rw [hMap]
    refine hVar.trans ?_
    unfold D
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by
      exact mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg 4))
    exact mul_le_mul hC (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hWgt _)
      (by positivity) ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hC)
  simp only [div_pow, integral_div]
  change (∫ z : U[k,l n], f (s • z.2) ∂μ) / W n ^ 2 ≤ (l n + 1 : ℝ) / W n ^ 2 * D
  calc
    _ ≤ (L : ℝ) * D / W n ^ 2 := div_le_div_of_nonneg_right hM (sq_nonneg _)
    _ = _ := by simp only [L, Nat.cast_add, Nat.cast_one]; ring

end NHBandPoisson
