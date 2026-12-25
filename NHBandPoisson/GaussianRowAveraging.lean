module

public import NHBandPoisson.GaussianRowMark

/-! Marked spectral averaging conditional on all but one row. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

/-- The variance of the normalized row action in the complex convention. -/
noncomputable def gaussianRowSpectralVariance (σ : ℝ≥0) (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) : ℝ :=
  2 * (gaussianRowActionVariance σ (fun j ↦ pinnedRowCandidate A z i (e j)) : ℝ)

/-- Marked row intensity given the exterior, with the row regressed at the
required action. -/
noncomputable def gaussianRowMarkedIntensity (W : ℕ) (A : BandMatrix W ℓ)
    (z : ℂ) (i : Site W ℓ) (e : J ↪ Site W ℓ)
    (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) : ℝ≥0∞ :=
  let a := fun j ↦ pinnedRowCandidate A z i (e j)
  let v := gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) A z i e
  ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / v) / Real.pi) *
    ∫⁻ x, H (z,addGaussianRow A i e (gaussianRowAtAction a z x))
      ∂Measure.pi (fun _ : J ↦ entryLaw W)

theorem measurable_gaussianRowSpectralVariance (σ : ℝ≥0) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralVariance σ p.1 p.2 i e) := by
  have ha : Measurable (fun p : BandMatrix W ℓ × ℂ ↦ fun j ↦ pinnedRowCandidate p.1 p.2 i (e j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pinnedRowCandidate_joint i).eval (a := e j)
  exact measurable_const.mul
    (NNReal.continuous_coe.measurable.comp ((continuous_gaussianRowActionVariance σ).measurable.comp ha))

theorem measurable_gaussianRowMarkedIntensity (i : Site W ℓ) (e : J ↪ Site W ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowMarkedIntensity W p.1 p.2 i e H) := by
  have ha : Measurable (fun p : BandMatrix W ℓ × ℂ ↦ fun j ↦ pinnedRowCandidate p.1 p.2 i (e j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pinnedRowCandidate_joint i).eval (a := e j)
  have hv := measurable_gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) i e
  have hcoeff : Measurable (fun p : BandMatrix W ℓ × ℂ ↦
      ENNReal.ofReal (Real.exp (-‖p.2‖ ^ 2 /
        gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) p.1 p.2 i e) / Real.pi)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.measurable.comp (((measurable_snd.norm.pow_const 2).neg).div hv)).div_const _))
  let G (p : (BandMatrix W ℓ × ℂ) × (J → ℂ)) :=
    gaussianRowAtAction (fun j ↦ pinnedRowCandidate p.1.1 p.1.2 i (e j)) p.1.2 p.2
  have hG : Measurable G := measurable_gaussianRowAtAction_joint.comp
    ((ha.comp measurable_fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hM : Measurable (fun p : (BandMatrix W ℓ × ℂ) × (J → ℂ) ↦ addGaussianRow p.1.1 i e (G p)) :=
    (continuous_addGaussianRow_joint i e).measurable.comp (measurable_fst.fst.prodMk hG)
  exact hcoeff.mul (hH.comp (measurable_fst.snd.prodMk hM)).lintegral_prod_right'

/-- The row's squared projector mark, expressed through the diagonal cofactor. -/
noncomputable def gaussianRowSpectralMark (W : ℕ) (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (pinDiagonalResidueWeight A i z) *
    ENNReal.ofReal (gaussianRowSpectralVariance ((6 * (W : ℝ≥0))⁻¹) A z i e)

theorem measurable_gaussianRowSpectralMark (i : Site W ℓ) (e : J ↪ Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralMark W p.1 p.2 i e) :=
  (ENNReal.measurable_ofReal.comp (measurable_pinDiagonalResidueWeight_spectral i)).mul
    (ENNReal.measurable_ofReal.comp (measurable_gaussianRowSpectralVariance _ i e))

theorem gaussianRowSpectralVariance_addGaussianRow (σ : ℝ≥0) (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x : J → ℂ) :
    gaussianRowSpectralVariance σ (addGaussianRow A i e x) z i e =
      gaussianRowSpectralVariance σ A z i e := by
  rw [gaussianRowSpectralVariance, pinnedRowCandidate_addGaussianRow]
  rfl

variable [DecidableEq J]

set_option maxHeartbeats 850000 in
/-- Exact row averaging for an exterior admitting a simple spectrum at
almost every choice of off-pin coefficients and at some diagonal. -/
theorem lintegral_gaussian_row_spectralAveraging (hW : 0 < W) (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (p : J) (hp : e p = i) (hA : ∀ j, A i j = 0)
    (hs : ∀ᵐ y ∂Measure.pi (fun _ : RowOffPin p ↦ entryLaw W),
      ∃ d, (addPinDiagonal (addGaussianRow A i e (insertPinnedRow p (y,0))) i d).charpoly.Separable)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, ∑ j, (let B := addGaussianRow A i e x
        let z := orderedEigenvalues B j
        gaussianRowSpectralMark W B z i e * H (z,B)) ∂Measure.pi (fun _ : J ↦ entryLaw W)) =
      ∫⁻ z, gaussianRowMarkedIntensity W A z i e H := by
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  let μ := Measure.pi (fun _ : J ↦ entryLaw W)
  let ν := Measure.pi (fun _ : RowOffPin p ↦ entryLaw W)
  let B (x : J → ℂ) := addGaussianRow A i e x
  let D (y : RowOffPin p → ℂ) := B (insertPinnedRow p (y,0))
  let V (z : ℂ) := gaussianRowSpectralVariance σ A z i e
  let F (x : J → ℂ) := ∑ j, (let z := orderedEigenvalues (B x) j
    gaussianRowSpectralMark W (B x) z i e * H (z,B x))
  let T (y : RowOffPin p → ℂ) (z : ℂ) := pinSpectralParameter (D y) i z
  let K (y : RowOffPin p → ℂ) (z : ℂ) := entryDensity W (T y z) *
    (ENNReal.ofReal (V z) * H (z,addPinDiagonal (D y) i (T y z)))
  have hcB : Continuous B := (continuous_addGaussianRow_joint i e).comp (continuous_const.prodMk continuous_id)
  have hB := hcB.measurable
  have hD : Measurable D := hB.comp ((continuous_insertPinnedRow p).comp (continuous_id.prodMk continuous_const)).measurable
  have hSpectral : Measurable (fun z : ℂ ↦ (A,z)) := measurable_const.prodMk measurable_id
  have hV : Measurable V := by
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ gaussianRowSpectralVariance σ q.1 q.2 i e) ∘
      fun z : ℂ ↦ (A,z))
    exact (measurable_gaussianRowSpectralVariance σ i e).comp hSpectral
  have hDZ : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ (D q.1,q.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have hT : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ T q.1 q.2) := by
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ pinSpectralParameter q.1 i q.2) ∘
      (fun q : (RowOffPin p → ℂ) × ℂ ↦ (D q.1,q.2)))
    exact (measurable_pinSpectralParameter_spectral i).comp hDZ
  have hK : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ K q.1 q.2) := by
    have hDT : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ (D q.1,T q.1 q.2)) :=
      (hD.comp measurable_fst).prodMk hT
    have hE : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ addPinDiagonal (D q.1) i (T q.1 q.2)) :=
      (continuous_addPinDiagonal_joint i).measurable.comp hDT
    have hMH : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ H (q.2,addPinDiagonal (D q.1) i (T q.1 q.2))) :=
      hH.comp (measurable_snd.prodMk hE)
    have hEV : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ ENNReal.ofReal (V q.2)) :=
      ENNReal.measurable_ofReal.comp (hV.comp measurable_snd)
    exact ((measurable_entryDensity W).comp hT).mul (hEV.mul hMH)
  have hF : Measurable F := by
    apply Finset.measurable_fun_sum
    intro j _
    have hE : Measurable (fun x ↦ orderedEigenvalues (B x) j) :=
      (measurable_orderedEigenvalues.eval (a := j)).comp hB
    exact ((measurable_gaussianRowSpectralMark i e).comp (hB.prodMk hE)).mul
      (hH.comp (hE.prodMk hB))
  have hSplit : (ν.prod (entryLaw W)).map (insertPinnedRow p) = μ := by
    simp only [ν, μ, entryLaw_eq_circularGaussian]
    exact map_prod_insertPinnedRow σ p
  change (∫⁻ x, F x ∂μ) = _
  rw [← hSplit, lintegral_map hF (continuous_insertPinnedRow p).measurable]
  have hFr : Measurable (fun q : (RowOffPin p → ℂ) × ℂ ↦ F (insertPinnedRow p q)) :=
    hF.comp (continuous_insertPinnedRow p).measurable
  rw [lintegral_prod _ hFr.aemeasurable]
  have hOne : ∀ᵐ y ∂ν, (∫⁻ d, F (insertPinnedRow p (y,d)) ∂entryLaw W) = ∫⁻ z, K y z := by
    filter_upwards [hs] with y hy
    let M (q : ℂ × ℂ) := ENNReal.ofReal (V q.1) * H (q.1,addPinDiagonal (D y) i q.2)
    have hM : Measurable M := (ENNReal.measurable_ofReal.comp (hV.comp measurable_fst)).mul
      (hH.comp (measurable_fst.prodMk ((continuous_addPinDiagonal (D y) i).measurable.comp measurable_snd)))
    refine (lintegral_congr (fun d ↦ ?_)).trans
      (lintegral_gaussian_diagonal_spectralAveraging hW (D y) i hy hM)
    apply Finset.sum_congr rfl
    intro j _
    have he : B (insertPinnedRow p (y,d)) = addPinDiagonal (D y) i d :=
      addGaussianRow_insertPinnedRow A i e p hp y d
    let z := orderedEigenvalues (B (insertPinnedRow p (y,d))) j
    change gaussianRowSpectralMark W (B (insertPinnedRow p (y,d))) z i e *
        H (z,B (insertPinnedRow p (y,d))) = _
    simp only [M, gaussianRowSpectralMark]
    rw [show gaussianRowSpectralVariance σ (B (insertPinnedRow p (y,d))) z i e = V z from
      gaussianRowSpectralVariance_addGaussianRow σ A z i e _]
    unfold z
    rw [he, mul_assoc]
  refine (lintegral_congr_ae hOne).trans ((lintegral_lintegral_swap (f := K) hK.aemeasurable).trans ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_shiftedPrincipalMinor_det_ne_zero_volume A i] with z hz
  let a (j : J) := pinnedRowCandidate A z i (e j)
  let G (x : J → ℂ) := H (z,B x)
  have ha : a p = 1 := by simp [a, hp]
  have hG : Measurable G := hH.comp (measurable_const.prodMk hB)
  have hEq (y : RowOffPin p → ℂ) : K y z =
      ENNReal.ofReal (V z) * (circularGaussianDensity σ (z - gaussianOffPinAction a p y) *
        G (solvedGaussianRow a p z y)) := by
    have ht : T y z = z - gaussianOffPinAction a p y :=
      pinSpectralParameter_eq_rowSolution A i e p hp y z hA hz
    dsimp only [K]
    rw [ht, show D y = addGaussianRow A i e (insertPinnedRow p (y,0)) from rfl,
      ← addGaussianRow_insertPinnedRow A i e p hp]
    unfold G B solvedGaussianRow
    exact mul_left_comm _ _ _
  rw [lintegral_congr hEq]
  have hPair : Measurable (fun y : RowOffPin p → ℂ ↦ (z,y)) :=
    measurable_const.prodMk measurable_id
  have hInt' : Measurable (fun y : RowOffPin p → ℂ ↦ circularGaussianDensity σ
      (z - gaussianOffPinAction a p y) * G (solvedGaussianRow a p z y)) := by
    change Measurable ((fun q : ℂ × (RowOffPin p → ℂ) ↦ circularGaussianDensity σ
      (q.1 - gaussianOffPinAction a p q.2) * G (solvedGaussianRow a p q.1 q.2)) ∘
      (fun y : RowOffPin p → ℂ ↦ (z,y)))
    exact (measurable_pinnedRowActionIntegrand σ a p
      (F := fun q : ℂ × (J → ℂ) ↦ G q.2) (hG.comp measurable_snd)).comp hPair
  rw [lintegral_const_mul _ hInt']
  have hReg := pinnedGaussianRowDensity_eq hσ a p ha hG z
  change ENNReal.ofReal (V z) * pinnedGaussianRowDensity σ a p G z = _
  rw [hReg, regressedGaussianRowDensity, ← mul_assoc]
  change ENNReal.ofReal (2 * (gaussianRowActionVariance σ a : ℝ)) *
    circularGaussianDensity (gaussianRowActionVariance σ a) z *
      (∫⁻ x, G (gaussianRowAtAction a z x) ∂Measure.pi (fun _ : J ↦ circularGaussian σ)) = _
  rw [ofReal_twiceVariance_mul_circularGaussianDensity (gaussianRowActionVariance_pos hσ ⟨p, by simp [ha]⟩)]
  unfold gaussianRowMarkedIntensity
  simp only [entryLaw_eq_circularGaussian]
  rfl

end NHBandPoisson
