module

public import NHBandPoisson.UnitaryDirection
public import NHBandPoisson.UnitaryEigenlines
public import NHBandPoisson.Disintegration
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The within-block coordinate tail for the actual marked eigenpair intensity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Classical
open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- Transfer any measurable property of unit projectors to almost every mark. -/
theorem ae_rightEigenpairIntensity_of_lineProjector (hW : 0 < W)
    {p : EigenpairMark W ℓ → Prop} (hp : MeasurableSet {m | p m})
    (h : ∀ (z : ℂ) (v : BandVector W ℓ), totalMass v = 1 → p (z, lineProjector v)) :
    ∀ᵐ m ∂rightEigenpairIntensity W ℓ, p m := by
  unfold rightEigenpairIntensity
  apply Measure.ae_smul_measure
  rw [rightEigenpairCountingMeasure, ae_finsetSum_measure_iff]
  intro j _
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hp).2
  filter_upwards [ae_charpoly_separable (ℓ := ℓ) hW] with A hA
  obtain ⟨v, hv, _, hP⟩ := orderedRightLine_spec hA j
  change p (orderedEigenvalues A j, orderedRightLine A j)
  rw [hP]
  exact h _ _ hv

/-- The real quadratic form of the marked projector compressed to one block. -/
noncomputable def markedDirectionSq (b : Fin ℓ) (x : Fin W → ℂ) (P : BandMatrix W ℓ) : ℝ :=
  (∑ i, ∑ k, conj (x i) * P (b, i) (b, k) * x k).re

theorem continuous_markedDirectionSq (b : Fin ℓ) :
    Continuous (fun p : (Fin W → ℂ) × BandMatrix W ℓ ↦ markedDirectionSq b p.1 p.2) := by
  unfold markedDirectionSq
  fun_prop

theorem markedDirectionSq_lineProjector (b : Fin ℓ) (x : Fin W → ℂ) (v : BandVector W ℓ) :
    markedDirectionSq b x (lineProjector v) =
      ‖directionInner x (fun i ↦ v (b, i))‖ ^ 2 := by
  have h : (∑ i, ∑ k, conj (x i) * lineProjector v (b, i) (b, k) * x k) =
      directionInner x (fun i ↦ v (b, i)) * conj (directionInner x (fun i ↦ v (b, i))) := by
    unfold directionInner
    rw [map_sum, Finset.sum_mul]
    simp only [map_mul, Complex.conj_conj, Finset.mul_sum, lineProjector, Matrix.vecMulVec_apply,
      Complex.conjCLE_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [markedDirectionSq, h, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The marked projector violates a prescribed coordinate-share threshold. -/
def coordinateShareMarks (i : Site W ℓ) (h : ℝ) : Set (BandMatrix W ℓ) :=
  {P | h * markedBlockMass P i.1 < (P i i).re}

theorem measurableSet_coordinateShareMarks (i : Site W ℓ) (h : ℝ) :
    MeasurableSet (coordinateShareMarks i h) :=
  measurableSet_lt ((continuous_const.mul (continuous_markedBlockMass i.1)).measurable)
    (Complex.continuous_re.comp (continuous_id.matrix_elem i i)).measurable

private theorem ae_directionLengthSq_pos (n : ℕ) (j : Fin (n + 1)) {σ : ℝ≥0} (hσ : 0 < σ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ), 0 < directionLengthSq x := by
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ)
  have he : MeasurableSet {x : Fin (n + 1) → ℂ | 0 < ‖x j‖ ^ 2} := by
    apply measurableSet_lt
    all_goals fun_prop
  have htail := circularGaussianPi_coordinate_share j hσ (le_refl (0 : ℝ)) zero_lt_one
  have hae : ∀ᵐ x ∂ν, 0 < ‖x j‖ ^ 2 :=
    (ae_iff_measure_eq he.nullMeasurableSet).2 (by simpa [ν] using htail)
  filter_upwards [hae] with x hx
  exact hx.trans_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))

private theorem jointDirectionalCoordinate_measurable {s : Set ℂ} (hs : MeasurableSet s)
    (b : Fin ℓ) (h : ℝ) :
    Measurable (({p : (Fin W → ℂ) × EigenpairMark W ℓ |
      p.2.1 ∈ s ∧ h * directionLengthSq p.1 * markedBlockMass p.2.2 b <
        markedDirectionSq b p.1 p.2.2}).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
  refine measurable_const.indicator (MeasurableSet.inter (hs.preimage ?_) (measurableSet_lt
    (f := fun p : (Fin W → ℂ) × EigenpairMark W ℓ ↦ h * directionLengthSq p.1 * markedBlockMass p.2.2 b)
    (g := fun p : (Fin W → ℂ) × EigenpairMark W ℓ ↦ markedDirectionSq b p.1 p.2.2) ?_ ?_))
  · exact measurable_fst.comp measurable_snd
  · apply Continuous.measurable
    exact (continuous_const.mul (continuous_directionLengthSq.comp continuous_fst)).mul
      ((continuous_markedBlockMass b).comp (continuous_snd.comp continuous_snd))
  · apply Continuous.measurable
    unfold markedDirectionSq
    fun_prop

/-- A single-coordinate tail under the actual joint eigenpair intensity,
uniform over every Borel spectral restriction. -/
theorem rightEigenpairIntensity_coordinateShare_le {n : ℕ} (b : Fin ℓ) (j : Fin (n + 1))
    {s : Set ℂ} (hs : MeasurableSet s) {h : ℝ} (hh : 0 ≤ h) (hh₁ : h < 1) :
    rightEigenpairIntensity (n + 1) ℓ (s ×ˢ coordinateShareMarks (b, j) h) ≤
      ENNReal.ofReal ((1 - h) ^ n) * spectralMarginal (n + 1) ℓ s := by
  let μ := rightEigenpairIntensity (n + 1) ℓ
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian (1 : ℝ≥0))
  let T := s ×ˢ coordinateShareMarks (b, j) h
  let F : EigenpairMark (n + 1) ℓ → ℝ≥0∞ := T.indicator (fun _ ↦ 1)
  let G (x : Fin (n + 1) → ℂ) (p : EigenpairMark (n + 1) ℓ) : ℝ≥0∞ :=
    ({q : (Fin (n + 1) → ℂ) × EigenpairMark (n + 1) ℓ |
      q.2.1 ∈ s ∧ h * directionLengthSq q.1 * markedBlockMass q.2.2 b <
        markedDirectionSq b q.1 q.2.2}).indicator (fun _ ↦ 1) (x, p)
  let B : EigenpairMark (n + 1) ℓ → ℝ≥0∞ :=
    (Prod.fst ⁻¹' s).indicator (fun _ ↦ ENNReal.ofReal ((1 - h) ^ n))
  have hW : 0 < n + 1 := Nat.succ_pos n
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt b.isLt
  let : IsProbabilityMeasure μ := isProbabilityMeasure_rightEigenpairIntensity hW hℓ
  have hT : MeasurableSet T := hs.prod (measurableSet_coordinateShareMarks (b, j) h)
  have hF : Measurable F := measurable_const.indicator hT
  have hG : Measurable (Function.uncurry G) := jointDirectionalCoordinate_measurable hs b h
  have hB : Measurable B := measurable_const.indicator (hs.preimage measurable_fst)
  have hchange : ∀ᵐ x ∂ν, (∫⁻ p, G x p ∂μ) = μ T := by
    filter_upwards [ae_directionLengthSq_pos n j (σ := 1) zero_lt_one] with x hx
    obtain ⟨U, hU, hU', hproj⟩ := exists_unitary_projection j x hx
    let V : Fin ℓ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Function.update (fun _ ↦ 1) b U
    have hV (c : Fin ℓ) : V c * (V c)ᴴ = 1 := by
      by_cases hc : c = b <;> simp [V, hc, hU]
    have hV' (c : Fin ℓ) : (V c)ᴴ * V c = 1 := by
      by_cases hc : c = b <;> simp [V, hc, hU']
    let D := diagonalBlockMatrix V
    have hC : Measurable (conjugateEigenpairMark D) := measurable_conjugateEigenpairMark D
    have hGx : Measurable (G x) := hG.comp (measurable_const.prodMk measurable_id)
    have he : ∀ᵐ p ∂μ, G x p = F (conjugateEigenpairMark D p) := by
      apply ae_rightEigenpairIntensity_of_lineProjector hW
        (measurableSet_eq_fun hGx (hF.comp hC))
      intro z v _
      change G x (z, lineProjector v) = F (z, D * lineProjector v * Dᴴ)
      rw [← lineProjector_mulVec]
      have hm : blockMass (D *ᵥ v) b = blockMass v b :=
        blockMass_diagonalBlockMatrix_mulVec V hV' v b
      have hj : (D *ᵥ v) (b, j) = (U *ᵥ (fun i ↦ v (b, i))) j := by
        rw [show D = diagonalBlockMatrix V from rfl, diagonalBlockMatrix_mulVec_block,
          show V b = U by simp [V]]
      simp only [F, G, T, Set.indicator, Set.mem_prod, coordinateShareMarks, Set.mem_ofPred_eq,
        markedBlockMass_lineProjector, lineProjector_apply_diag, markedDirectionSq_lineProjector, hm, hj]
      rw [← hproj]
      have hl : directionLengthSq x * (h * blockMass v b) =
          h * directionLengthSq x * blockMass v b := by ring
      simp only [← hl, mul_lt_mul_iff_right₀ hx]
    rw [lintegral_congr_ae he, lintegral_rightEigenpairIntensity_conjugation V hV hV' hF]
    simp [F, lintegral_indicator_const hT, μ]
  have htail : ∀ᵐ p ∂μ, (∫⁻ x, G x p ∂ν) ≤ B p := by
    have hswapG : Measurable (Function.uncurry (fun p x ↦ G x p)) :=
      hG.comp measurable_swap
    have hm : Measurable (fun p ↦ ∫⁻ x, G x p ∂ν) := hswapG.lintegral_prod_right
    apply ae_rightEigenpairIntensity_of_lineProjector hW (measurableSet_le hm hB)
    intro z v _
    by_cases hz : z ∈ s
    · let w (i : Fin (n + 1)) := v (b, i)
      have hm : markedBlockMass (lineProjector v) b = directionLengthSq w :=
        markedBlockMass_lineProjector v b
      let S : Set (Fin (n + 1) → ℂ) :=
        {x | h * directionLengthSq x * directionLengthSq w < ‖directionInner x w‖ ^ 2}
      have hS : MeasurableSet S := by
        apply measurableSet_lt
        · exact ((continuous_const.mul continuous_directionLengthSq).mul continuous_const).measurable
        · exact ((continuous_directionInner.comp (continuous_id.prodMk continuous_const)).norm.pow 2).measurable
      have hGe : (fun x ↦ G x (z, lineProjector v)) = S.indicator (fun _ ↦ 1) := by
        ext x
        simp [G, S, hz, hm, markedDirectionSq_lineProjector, Set.indicator, w]
      rw [hGe, lintegral_indicator_const hS, one_mul]
      change ν S ≤ B (z, lineProjector v)
      simp only [B, Set.indicator_of_mem (show (z, lineProjector v) ∈ Prod.fst ⁻¹' s from hz)]
      rcases (directionLengthSq_nonneg w).eq_or_lt with he | hp
      · have hw : w = 0 := (directionLengthSq_eq_zero_iff w).1 he.symm
        simp [S, hw, directionInner, directionLengthSq]
      · exact (circularGaussianPi_direction_share j w hp (σ := 1) zero_lt_one hh hh₁).le
    · simp [G, hz, B, Set.indicator]
  have hswap : (∫⁻ x, ∫⁻ p, G x p ∂μ ∂ν) = ∫⁻ p, ∫⁻ x, G x p ∂ν ∂μ :=
    lintegral_lintegral_swap hG.aemeasurable
  calc
    μ T = ∫⁻ x, ∫⁻ p, G x p ∂μ ∂ν := by
      rw [lintegral_congr_ae hchange, lintegral_const, measure_univ, mul_one]
    _ = _ := hswap
    _ ≤ ∫⁻ p, B p ∂μ := lintegral_mono_ae htail
    _ = _ := by
      rw [show (∫⁻ p, B p ∂μ) = ENNReal.ofReal ((1 - h) ^ n) * μ (Prod.fst ⁻¹' s) from
        lintegral_indicator_const (hs.preimage measurable_fst) _]
      rw [spectralMarginal, Measure.fst, Measure.map_apply measurable_fst hs]

/-- A single-coordinate share bound conditional on the selected eigenvalue,
for almost every value under the spectral marginal. -/
theorem ae_rightConditional_coordinateShare_le {n : ℕ} (b : Fin ℓ) (j : Fin (n + 1))
    {h : ℝ} (hh : 0 ≤ h) (hh₁ : h < 1) :
    ∀ᵐ z ∂spectralMarginal (n + 1) ℓ,
      rightConditional (Nat.succ_pos n) (Nat.zero_lt_of_lt b.isLt) z
        (coordinateShareMarks (b, j) h) ≤ ENNReal.ofReal ((1 - h) ^ n) := by
  let hW := Nat.succ_pos n
  let hℓ := Nat.zero_lt_of_lt b.isLt
  let : IsProbabilityMeasure (spectralMarginal (n + 1) ℓ) :=
    isProbabilityMeasure_spectralMarginal hW hℓ
  let t := coordinateShareMarks (b, j) h
  have ht := measurableSet_coordinateShareMarks (b, j) h
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((rightConditional hW hℓ).measurable_coe ht)
  intro s hs _
  rw [setLIntegral_const, ← rightEigenpairIntensity_apply_prod hW hℓ hs ht]
  exact rightEigenpairIntensity_coordinateShare_le b j hs hh hh₁

end NHBandPoisson
