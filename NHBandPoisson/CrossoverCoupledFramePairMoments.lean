module

public import NHBandPoisson.CrossoverUnrestrictedFrameSiteMoments
public import NHBandPoisson.CrossoverHierarchicalCouplingLoss
public import NHBandPoisson.CrossoverHierarchicalFrameSiteMoments

/-! The coupled frame laws have uniform local moments and bounded total
squared adjacent-pair error in the norm of the actual action. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates k
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

theorem integrable_nonneg_le_toReal_of_lintegral_ofReal_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C.toReal := by
  have hp := ae_of_all μ hf₀
  have hI : Integrable f μ :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (h.trans_lt (lt_top_iff_ne_top.mpr hC))⟩
  have hM := ENNReal.toReal_mono hC h
  rw [← ofReal_integral_eq_lintegral_ofReal hI hp, ENNReal.toReal_ofReal (integral_nonneg hf₀)] at hM
  exact ⟨hI, hM⟩

private theorem lintegral_frame_pair_pow_le_of_site_bounds
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k p : ℕ} (hp : 0 < p)
    (x y : Ω → HermitianMatrixCoordinates k) (hx : Measurable x) (hy : Measurable y)
    (s : ℝ) {C : ℝ≥0∞}
    (hX : (∫⁻ z, ENNReal.ofReal (crossoverFrameSitePowerSum s p (x z)) ∂μ) ≤ C)
    (hY : (∫⁻ z, ENNReal.ofReal (crossoverFrameSitePowerSum s p (y z)) ∂μ) ≤ C) :
    (∫⁻ z, ENNReal.ofReal (‖s • (x z, y z)‖ ^ p) ∂μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (C + C) := by
  let A := ENNReal.ofReal ((2 : ℝ) ^ p)
  let f (z : Ω) := ENNReal.ofReal (crossoverFrameSitePowerSum s p (x z))
  let g (z : Ω) := ENNReal.ofReal (crossoverFrameSitePowerSum s p (y z))
  have hf : Measurable f := ((measurable_crossoverFrameSitePowerSum s p).comp hx).ennreal_ofReal
  have hg : Measurable g := ((measurable_crossoverFrameSitePowerSum s p).comp hy).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, A * (f z + g z) ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (‖s • (x z, y z)‖ ^ p) ≤ A * (f z + g z)
      unfold A f g
      rw [← ENNReal.ofReal_add (crossoverFrameSitePowerSum_nonneg _ _ _)
        (crossoverFrameSitePowerSum_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_crossoverFramePair_pow_le (x z) (y z) s hp)
    _ ≤ _ := by
      have hm : Measurable (fun z ↦ f z + g z) := hf.add hg
      rw [lintegral_const_mul _ hm, lintegral_add_left hf]
      exact mul_le_mul' le_rfl (add_le_add hX hY)

set_option maxHeartbeats 6100000 in
theorem exists_integral_crossoverCoupledFramePairPow_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k p : ℕ) (hp : 0 < p) :
    ∃ B ≥ 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W →
      ∀ i j : Fin (n + 1),
      let μ := crossoverHierarchicalFrameCoupling n q W k
      let f (x : U[k,n]) := ‖Real.sqrt W • (ginibreFrameCloseCoordinates x.1 i,
        ginibreFrameCloseCoordinates x.1 j)‖ ^ p
      let g (x : U[k,n]) := ‖Real.sqrt W • (x.2 i, x.2 j)‖ ^ p
      Integrable f μ ∧ Integrable g μ ∧ (∫ x, f x ∂μ) + (∫ x, g x ∂μ) ≤ B := by
  obtain ⟨C, hC, hOld⟩ := exists_lintegral_crossoverHierarchicalFrameSitePowerSum_le hδ hδ' k p
  obtain ⟨D, hD, hNew⟩ := exists_lintegral_crossoverUnrestrictedFrameSitePowerSum_le hδ hδ' k p
  let A := ENNReal.ofReal ((2 : ℝ) ^ p)
  let B₀ := A * (C + C)
  let B₁ := A * (D + D)
  have hB₀ : B₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hC, hC⟩)
  have hB₁ : B₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hD, hD⟩)
  refine ⟨B₀.toReal + B₁.toReal, by positivity, ?_⟩
  intro n hn q W hq hBulk hW i j μ f g
  let K := ginibreCyclicComplexRowCovariance n q W
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let s := Real.sqrt W
  let X (a : Fin (n + 1)) (z : U[k,n]) := ginibreFrameCloseCoordinates z.1 a
  let Y (a : Fin (n + 1)) (z : U[k,n]) := z.2 a
  have hX (a : Fin (n + 1)) : Measurable (X a) :=
    ((measurable_pi_apply a).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
  have hY (a : Fin (n + 1)) : Measurable (Y a) := (measurable_pi_apply a).comp measurable_snd
  have hPair : Continuous (fun z : HermitianMatrixCoordinates k × HermitianMatrixCoordinates k ↦
      ‖s • z‖ ^ p) := by
    simp only [norm_smul]
    exact (continuous_const.mul continuous_norm).pow _
  have hF : Measurable f := hPair.measurable.comp ((hX i).prodMk (hX j))
  have hG : Measurable g := hPair.measurable.comp ((hY i).prodMk (hY j))
  have hCM (a : Fin (n + 1)) :
      (∫⁻ z, ENNReal.ofReal (crossoverFrameSitePowerSum s p (X a z)) ∂μ) ≤ C := by
    let R (x : F[k,n]) := ENNReal.ofReal (crossoverFrameSitePowerSum s p (ginibreFrameCloseCoordinates x a))
    have hR : Measurable R := ((measurable_crossoverFrameSitePowerSum s p).comp
      ((measurable_pi_apply a).comp measurable_ginibreFrameCloseCoordinates)).ennreal_ofReal
    change (∫⁻ z, R z.1 ∂μ) ≤ C
    rw [← lintegral_map hR measurable_fst, map_fst_crossoverHierarchicalFrameCoupling n q W hK k]
    exact hOld n hq hBulk hW a
  have hDM (a : Fin (n + 1)) :
      (∫⁻ z, ENNReal.ofReal (crossoverFrameSitePowerSum s p (Y a z)) ∂μ) ≤ D :=
    hNew hn hq hBulk hW a
  have hFM := lintegral_frame_pair_pow_le_of_site_bounds μ hp (X i) (X j) (hX i) (hX j) s (hCM i) (hCM j)
  have hGM := lintegral_frame_pair_pow_le_of_site_bounds μ hp (Y i) (Y j) (hY i) (hY j) s (hDM i) (hDM j)
  obtain ⟨hFI, hFB⟩ := integrable_nonneg_le_toReal_of_lintegral_ofReal_le hF
    (fun z ↦ pow_nonneg (norm_nonneg _) p) hB₀ hFM
  obtain ⟨hGI, hGB⟩ := integrable_nonneg_le_toReal_of_lintegral_ofReal_le hG
    (fun z ↦ pow_nonneg (norm_nonneg _) p) hB₁ hGM
  exact ⟨hFI, hGI, add_le_add hFB hGB⟩

end NHBandPoisson
