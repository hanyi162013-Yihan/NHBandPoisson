module

public import NHBandPoisson.CrossoverCoupledFramePairMoments
public import NHBandPoisson.CrossoverFrameQuarticMultilinear
public import NHBandPoisson.CrossoverQuarticCouplingBound
public import NHBandPoisson.CrossoverFrameCubicQuarticReduction

/-! At critical width, replacing the conditioned frame by the
unrestricted cyclic Gaussian changes the scaled quartic sum by an
error vanishing in mean. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates (k + 1)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

set_option maxHeartbeats 11000000 in
theorem tendsto_integral_abs_crossoverQuarticFrameCoupling_sub_zero
    (q W : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hW : ∀ n, 0 < W n) (hWinf : Tendsto W atTop atTop)
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    {H : ℝ} (hRatio : ∀ᶠ n in atTop, ((l n + 1 : ℕ) : ℝ) ≤ H * W n) (k : ℕ) :
    Tendsto (fun n ↦ (∫ z : U[k,l n], |crossoverCyclicFrameTaylorCoefficient (q n) 4
        (Real.sqrt (W n) • ginibreFrameCloseCoordinates z.1) -
        crossoverCyclicFrameTaylorCoefficient (q n) 4 (Real.sqrt (W n) • z.2)|
      ∂crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)) / W n) atTop (𝓝 0) := by
  let μ (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k + 1)
  let L (n : ℕ) := l n + 1
  let s (n : ℕ) := Real.sqrt (W n)
  let e (n : ℕ) := (finRotate (L n)).symm
  let F (n : ℕ) := crossoverFrameQuarticMultilinear k (q n)
  let x (n : ℕ) (i : Fin (L n)) (z : U[k,l n]) :=
    s n • (ginibreFrameCloseCoordinates z.1 i, ginibreFrameCloseCoordinates z.1 (e n i))
  let y (n : ℕ) (i : Fin (L n)) (z : U[k,l n]) := s n • (z.2 i, z.2 (e n i))
  obtain ⟨C, _, hOp⟩ := exists_norm_crossoverFrameQuarticMultilinear_le k
  obtain ⟨B, hB, hMom⟩ := exists_integral_crossoverCoupledFramePairPow_le hδ hδ' (k + 1) 6 (by decide)
  obtain ⟨D, hD, hLoss⟩ := exists_lintegral_crossoverHierarchicalFrameCouplingError_le hδ hδ' (k + 1)
  let D' := ENNReal.ofReal 8 * D
  have hD' : D' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hE (n : ℕ) :
      (∫⁻ z : U[k,l n], ENNReal.ofReal (∑ i, ‖x n i z - y n i z‖ ^ 2) ∂μ n) ≤ D' := by
    calc
      _ ≤ ∫⁻ z : U[k,l n], ENNReal.ofReal 8 *
          ENNReal.ofReal (crossoverFrameCouplingError (s n) z) ∂μ n := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (∑ i, ‖x n i z - y n i z‖ ^ 2) ≤
          ENNReal.ofReal 8 * ENNReal.ofReal (crossoverFrameCouplingError (s n) z)
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        apply ENNReal.ofReal_le_ofReal
        have he (i : Fin (L n)) : x n i z - y n i z =
            s n • (ginibreFrameCloseCoordinates z.1 i - z.2 i,
              ginibreFrameCloseCoordinates z.1 (e n i) - z.2 (e n i)) := by
          unfold x y
          rw [← smul_sub]
          rfl
        simp_rw [he]
        exact sum_adjacent_norm_sq_crossoverFrameCoupling_le (s n) z (e n)
      _ ≤ _ := by
        rw [lintegral_const_mul _ (measurable_crossoverFrameCouplingError (s n)).ennreal_ofReal]
        exact mul_le_mul' le_rfl (hLoss (l n) (hq n) (hBulk n) (hW n))
  have hF (n : ℕ) : ‖F n‖ ≤ C := hOp (hq n) ((hBulk n).trans (by linarith))
  have hTot (n : ℕ) :
      (∀ i, Integrable (fun z ↦ ‖x n i z - y n i z‖ ^ 2) (μ n)) ∧
        (∑ i, ∫ z, ‖x n i z - y n i z‖ ^ 2 ∂μ n) ≤ D'.toReal := by
    let R (i : Fin (L n)) (z : U[k,l n]) := ‖x n i z - y n i z‖ ^ 2
    have hR (i : Fin (L n)) : Measurable (R i) := by
      have hX (j : Fin (L n)) : Measurable (fun z : U[k,l n] ↦
          ginibreFrameCloseCoordinates z.1 j) :=
        ((measurable_pi_apply j).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
      have hY (j : Fin (L n)) : Measurable (fun z : U[k,l n] ↦ z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      let E := HermitianMatrixCoordinates (k + 1) × HermitianMatrixCoordinates (k + 1)
      have hc : Continuous (fun p : E ↦ ‖s n • p‖ ^ 2) := by
        simp only [norm_smul]
        exact (continuous_const.mul continuous_norm).pow 2
      have hP : Measurable (fun z : U[k,l n] ↦
          (ginibreFrameCloseCoordinates z.1 i - z.2 i,
            ginibreFrameCloseCoordinates z.1 (e n i) - z.2 (e n i))) :=
        ((hX i).sub (hY i)).prodMk ((hX (e n i)).sub (hY (e n i)))
      have he : R i = (fun p : E ↦ ‖s n • p‖ ^ 2) ∘
          (fun z : U[k,l n] ↦ (ginibreFrameCloseCoordinates z.1 i - z.2 i,
            ginibreFrameCloseCoordinates z.1 (e n i) - z.2 (e n i))) := by
        funext z
        simp only [R, x, y, ← smul_sub, Function.comp_apply]
        rfl
      rw [he]
      exact hc.measurable.comp hP
    have hI (i : Fin (L n)) : Integrable (R i) (μ n) := by
      have hi : (∫⁻ z, ENNReal.ofReal (R i z) ∂μ n) ≤ D' := by
        refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans (hE n)
        exact Finset.single_le_sum (f := fun j ↦ R j z) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (integrable_nonneg_le_toReal_of_lintegral_ofReal_le (hR i) (fun _ ↦ sq_nonneg _) hD' hi).1
    have hTotal := integrable_nonneg_le_toReal_of_lintegral_ofReal_le
      (Finset.measurable_fun_sum _ (fun i _ ↦ hR i))
      (fun z ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _ : ∀ i : Fin (L n), i ∈ Finset.univ → 0 ≤ R i z))
      hD' (hE n)
    refine ⟨hI, ?_⟩
    rw [← integral_finsetSum _ (fun i _ ↦ hI i)]
    exact hTotal.2
  have hM : ∀ᶠ n in atTop, ∀ i,
      Integrable (fun z ↦ ‖x n i z‖ ^ 6) (μ n) ∧
      Integrable (fun z ↦ ‖y n i z‖ ^ 6) (μ n) ∧
      (∫ z, ‖x n i z‖ ^ 6 ∂μ n) + (∫ z, ‖y n i z‖ ^ 6 ∂μ n) ≤ B := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    exact fun i ↦ hMom hn (hq n) (hBulk n) (hW n) i (e n i)
  have h := tendsto_integral_abs_scaled_quartic_sum_sub_zero L W hWinf F μ x y hB hRatio
    (Eventually.of_forall hF) (Eventually.of_forall hTot) hM
  refine h.congr fun n ↦ ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change |∑ i, (F n (fun _ ↦ x n i z) - F n (fun _ ↦ y n i z))| = _
  unfold crossoverCyclicFrameTaylorCoefficient
  rw [← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show x n i z = ((s n • ginibreFrameCloseCoordinates z.1) i,
      (s n • ginibreFrameCloseCoordinates z.1) (e n i)) from rfl,
    show y n i z = ((s n • z.2) i, (s n • z.2) (e n i)) from rfl]
  unfold F
  rw [crossoverFrameQuarticMultilinear_eq_coefficient, crossoverFrameQuarticMultilinear_eq_coefficient]

end NHBandPoisson
