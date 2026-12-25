module

public import NHBandPoisson.DelocalizedSiteParticipationLimit
public import NHBandPoisson.OpenEigenlineBlockDirectionLaw

/-! At growing width, the site inverse participation ratio is twice
the block inverse participation ratio after the respective normalizations.
The relative estimate is simultaneous over all left and right eigenlines. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L : ℕ}

def siteToBlockIPRScore (ε : ℝ) (v : BandVector W L) : ℝ :=
  |normalizedSiteIPR v - 2 * normalizedBlockIPR v| - ε * normalizedBlockIPR v

theorem continuous_siteToBlockIPRScore (ε : ℝ) :
    Continuous (siteToBlockIPRScore (W := W) (L := L) ε) :=
  (continuous_normalizedSiteIPR.sub
    (continuous_const.mul continuous_normalizedBlockIPR)).abs.sub
    (continuous_const.mul continuous_normalizedBlockIPR)

theorem siteToBlockIPRScore_pos_iff (hL : 0 < L) {v : BandVector W L}
    (hv : totalMass v = 1) (ε : ℝ) :
    0 < siteToBlockIPRScore ε v ↔
      ε < |normalizedSiteIPR v / normalizedBlockIPR v - 2| := by
  have hB : 0 < normalizedBlockIPR v := by
    linarith [normalizedBlockIPR_sub_one_eq hL hv,
      div_nonneg (Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) ↦
        sq_nonneg ((L : ℝ) * blockMass v b - 1))) (Nat.cast_nonneg L)]
  rw [siteToBlockIPRScore, sub_pos, div_sub' hB.ne', abs_div, abs_of_pos hB,
    lt_div_iff₀ hB, mul_comm (normalizedBlockIPR v) 2]

def siteToBlockIPRFailure (ε : ℝ) : Set (BandMatrix W L) :=
  {A | ∃ (z : ℂ) (v : BandVector W L), totalMass v = 1 ∧
    (RightEigenpair A z v ∨ LeftEigenpair A z v) ∧ 0 < siteToBlockIPRScore ε v}

theorem measurableSet_siteToBlockIPRFailure (ε : ℝ) :
    MeasurableSet (siteToBlockIPRFailure (W := W) (L := L) ε) := by
  have hEq : siteToBlockIPRFailure (W := W) (L := L) ε =
      ⋃ n : ℕ, bad (-(n : ℝ)) (siteToBlockIPRScore ε) 0 := by
    ext A
    constructor
    · rintro ⟨z, v, hv, hEig, hScore⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖ ^ 2)
      refine mem_iUnion.mpr ⟨n, mem_bad_iff.mpr ⟨z, ?_, v, hv, hEig, hScore⟩⟩
      change ‖z‖ ^ 2 ≤ 1 - -(n : ℝ)
      linarith
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      obtain ⟨z, _, v, hv, hEig, hScore⟩ := mem_bad_iff.mp hn
      exact ⟨z, v, hv, hEig, hScore⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_bad (continuous_siteToBlockIPRScore ε)

theorem measure_siteToBlockIPRFailure_le_counting (μ : Measure (BandMatrix W L))
    (hSep : ∀ᵐ A ∂μ, A.charpoly.Separable) (hInv : μ.map Matrix.conjTranspose = μ) (ε : ℝ) :
    μ (siteToBlockIPRFailure ε) ≤
      2 * (∑ j : Fin (Fintype.card (Site W L)), μ.map (indexedRightEigenpair j))
        (rightEigenlineShareFailure ε) := by
  let S := rightEigenlineShareFailure (W := W) (L := L) ε
  let E := ⋃ j : Fin (Fintype.card (Site W L)), (indexedRightEigenpair j) ⁻¹' S
  let T : BandMatrix W L → BandMatrix W L := Matrix.conjTranspose
  have hS : MeasurableSet S := measurableSet_rightEigenlineShareFailure ε
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun j ↦ measurable_indexedRightEigenpair j hS
  have hT : Measurable T := (continuous_adjoint W L).measurable
  have hAdj : μ (T ⁻¹' E) = μ E := by rw [← Measure.map_apply hT hE, hInv]
  have hSepAdj : ∀ᵐ A ∂μ, (T A).charpoly.Separable := by
    have h : ∀ᵐ A ∂μ.map T, A.charpoly.Separable := hInv.symm ▸ hSep
    exact ae_of_ae_map hT.aemeasurable h
  have cover (A : BandMatrix W L) (hA : A.charpoly.Separable)
      (z : ℂ) (v : BandVector W L) (hv : totalMass v = 1) (hEig : RightEigenpair A z v)
      (hBad : 0 < siteToBlockIPRScore ε v) : A ∈ E := by
    have hRoot := (exists_unit_rightEigenpair_iff_isRoot A z).mp ⟨v, hv, hEig⟩
    have hMem := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot
    obtain ⟨j, hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp hMem
    obtain ⟨w, hw, hWLine, hP⟩ := orderedRightLine_spec hA j
    rw [hj] at hWLine
    have hJ : indexedRightEigenpair j A = (z, lineProjector v) :=
      Prod.ext hj (hP.trans (rightEigenpair_lineProjector_unique hA hw hv hWLine hEig))
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change indexedRightEigenpair j A ∈ S
    rw [hJ]
    by_contra hFail
    have hGood (b : Fin L) :
        |normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2| ≤ ε := by
      by_contra! h
      exact hFail (mem_iUnion.mpr ⟨b, h.le⟩)
    exact (sub_pos.mp hBad).not_ge (abs_normalizedSiteIPR_sub_twoBlockIPR_le hGood)
  have hCover : ∀ᵐ A ∂μ, A ∈ siteToBlockIPRFailure ε → A ∈ E ∪ T ⁻¹' E := by
    filter_upwards [hSep, hSepAdj] with A hA hAT
    rintro ⟨z, v, hv, hEig | hEig, hBad⟩
    · exact Or.inl (cover A hA z v hv hEig hBad)
    · exact Or.inr (cover (T A) hAT (Complex.conjCLE z) v hv (by simpa [T, LeftEigenpair] using hEig) hBad)
  have hCount : μ E ≤
      (∑ j : Fin (Fintype.card (Site W L)), μ.map (indexedRightEigenpair j)) S := by
    rw [Measure.finsetSum_apply]
    simpa only [Measure.map_apply (measurable_indexedRightEigenpair _) hS] using
      measure_iUnion_fintype_le μ (fun j ↦ (indexedRightEigenpair j) ⁻¹' S)
  calc
    _ ≤ μ (E ∪ T ⁻¹' E) := measure_mono_ae hCover
    _ ≤ 2 * μ E := by simpa only [hAdj, two_mul] using measure_union_le E (T ⁻¹' E) (μ := μ)
    _ ≤ _ := mul_le_mul_of_nonneg_left hCount zero_le

theorem matrixLaw_siteToBlockIPRFailure_le (hW : 0 < W) (hL : 4 ≤ L) (ε : ℝ) :
    matrixLaw W L (siteToBlockIPRFailure ε) ≤
      2 * (((W * L : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) *
        sphericalCoordinateShareLaw W {u | ε ≤ |normalizedBlockShareIPR u - 2|})) := by
  have h := measure_siteToBlockIPRFailure_le_counting (matrixLaw W L)
    (ae_charpoly_separable hW) (matrixLaw_map_adjoint W L) ε
  change _ ≤ 2 * rightEigenpairCountingMeasure W L (rightEigenlineShareFailure ε) at h
  rw [rightEigenpairCountingMeasure_eq hW (by omega : 0 < L)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rightEigenpairIntensity_rightEigenlineShareFailure_le hW hL ε) zero_le) zero_le)

theorem map_openRightEigenpairCountingMeasure_onlyCoordinateShares (hW : 0 < W) :
    (openRightEigenpairCountingMeasure W L).map (fun p ↦ eigenlineCoordinateShares p.2) =
      ((W * L : ℕ) : ℝ≥0∞) • blockCoordinateShareLaw W L := by
  let f (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  have hf : Measurable f :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hTotal : openRightEigenpairCountingMeasure W L univ = ((W * L : ℕ) : ℝ≥0∞) := by
    rw [openRightEigenpairCountingMeasure, Measure.finsetSum_apply]
    simp [Measure.map_apply (measurable_indexedRightEigenpair _) MeasurableSet.univ,
      Site, Nat.mul_comm]
  change (openRightEigenpairCountingMeasure W L).map (Prod.snd ∘ f) = _
  rw [← Measure.map_map measurable_snd hf,
    show (openRightEigenpairCountingMeasure W L).map f = _ from
      map_openRightEigenpairCountingMeasure_blockCoordinateShares hW,
    Measure.map_snd_prod, Measure.map_apply measurable_spectralAndBlockMasses MeasurableSet.univ,
    preimage_univ, hTotal]

theorem openMatrixLaw_siteToBlockIPRFailure_le (hW : 0 < W) (ε : ℝ) :
    openMatrixLaw W L (siteToBlockIPRFailure ε) ≤
      2 * (((W * L : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) *
        sphericalCoordinateShareLaw W {u | ε ≤ |normalizedBlockShareIPR u - 2|})) := by
  have h := measure_siteToBlockIPRFailure_le_counting (openMatrixLaw W L)
    (ae_openCharpoly_separable hW) (openMatrixLaw_map_adjoint W L) ε
  change _ ≤ 2 * openRightEigenpairCountingMeasure W L (rightEigenlineShareFailure ε) at h
  have hRead : Measurable (fun p : EigenpairMark W L ↦ eigenlineCoordinateShares p.2) :=
    measurable_eigenlineCoordinateShares.comp measurable_snd
  rw [rightEigenlineShareFailure, ← Measure.map_apply hRead (measurableSet_blockShareIPRBad ε),
    map_openRightEigenpairCountingMeasure_onlyCoordinateShares hW, Measure.smul_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (blockCoordinateShareLaw_IPRBad_le ε) zero_le) zero_le)

theorem eventually_siteToBlockIPRFailure_le_rpow (W L : ℕ → ℕ)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) {a ε : ℝ} (ha : 0 < a)
    (hWide : ∀ᶠ n in atTop, ((W n * L n : ℕ) : ℝ) ^ a ≤ (W n : ℝ))
    (hε : 0 < ε) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n in atTop,
      matrixLaw (W n) (L n) (siteToBlockIPRFailure ε) ≤
        ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) ∧
      openMatrixLaw (W n) (L n) (siteToBlockIPRFailure ε) ≤
        ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) := by
  let N (n : ℕ) : ℝ := ((W n * L n : ℕ) : ℝ)
  have hNReal : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hWidthReal : Tendsto (fun n ↦ (W n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hWide ((tendsto_rpow_atTop ha).comp hNReal)
  have hWidth : Tendsto W atTop atTop := by
    refine tendsto_atTop.mpr fun k ↦ ?_
    filter_upwards [hWidthReal.eventually_ge_atTop (k : ℝ)] with n hn
    exact_mod_cast hn
  let K := (D + 3) / a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hShape := (eventually_measureReal_sphericalCoordinateShareLaw_IPR_abs_ge_le_rpow hε K).filter_mono hWidth
  filter_upwards [hShape, hWide, hNReal.eventually_ge_atTop 2] with n hS hNW hN₂
  have hN₀ : 0 < N n := by linarith
  have hL₀ : (L n : ℝ) ≤ N n := by
    change (L n : ℝ) ≤ ((W n * L n : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left (L n) (hW n)
  have hScale : (W n : ℝ) ^ (-K) ≤ N n ^ (-(D + 3)) := by
    have h := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hN₀ a) (show N n ^ a ≤ (W n : ℝ) from hNW) (neg_nonpos.mpr hK)
    rw [← Real.rpow_mul hN₀.le, mul_neg, show a * K = D + 3 by dsimp [K]; field_simp] at h
    exact h
  have hTail : sphericalCoordinateShareLaw (W n) {u | ε ≤ |normalizedBlockShareIPR u - 2|} ≤
      ENNReal.ofReal (N n ^ (-(D + 3))) := by
    have h := ENNReal.ofReal_le_ofReal (hS.trans hScale)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have hBound : 2 * (((W n * L n : ℕ) : ℝ≥0∞) * ((L n : ℝ≥0∞) *
      sphericalCoordinateShareLaw (W n) {u | ε ≤ |normalizedBlockShareIPR u - 2|})) ≤
      ENNReal.ofReal (N n ^ (-D)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hTail zero_le) zero_le) zero_le).trans ?_
    rw [← ENNReal.ofReal_natCast (W n * L n), ← ENNReal.ofReal_natCast (L n),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    change 2 * (N n * ((L n : ℝ) * N n ^ (-(D + 3)))) ≤ N n ^ (-D)
    calc
      _ ≤ N n * (N n * (N n * N n ^ (-(D + 3)))) :=
        mul_le_mul hN₂
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL₀ (by positivity)) hN₀.le)
          (by positivity) hN₀.le
      _ = _ := by
        rw [← mul_assoc, ← mul_assoc, show N n * N n * N n = N n ^ (3 : ℕ) by ring,
          ← Real.rpow_natCast, ← Real.rpow_add hN₀]
        congr 1
        push_cast
        ring
  exact ⟨(matrixLaw_siteToBlockIPRFailure_le (hW n) (hL n) ε).trans hBound,
    (openMatrixLaw_siteToBlockIPRFailure_le (hW n) ε).trans hBound⟩

theorem exists_vanishing_siteToBlockIPRError (W L : ℕ → ℕ)
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) {a : ℝ} (ha : 0 < a)
    (hWide : ∀ᶠ n in atTop, ((W n * L n : ℕ) : ℝ) ^ a ≤ (W n : ℝ))
    (D : ℝ) (hD : 0 < D) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        matrixLaw (W n) (L n) (siteToBlockIPRFailure (ε n)) ≤
          ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) ∧
        openMatrixLaw (W n) (L n) (siteToBlockIPRFailure (ε n)) ≤
          ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) :=
  exists_vanishing_error_eventually fun _ hε ↦
    eventually_siteToBlockIPRFailure_le_rpow W L hW hL hN ha hWide hε D hD

end NHBandPoisson
