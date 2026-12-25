module

public import NHBandPoisson.SphericalShareParticipationConcentration
public import NHBandPoisson.EigenlineSiteParticipationMean
public import NHBandPoisson.SiteParticipationAcrossRegimes
public import NHBandPoisson.ProfileIntensity

/-! On flat block profiles the complex spherical factor gives
a simultaneous limit of two for the normalized site inverse
participation ratio. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W L : ℕ}

def blockShareIPRBad (ε : ℝ) : Set (Fin L → Fin W → ℝ) :=
  ⋃ b : Fin L, {u | ε ≤ |normalizedBlockShareIPR (u b) - 2|}

theorem measurableSet_blockShareIPRBad (ε : ℝ) : MeasurableSet (blockShareIPRBad (W := W) (L := L) ε) :=
  MeasurableSet.iUnion fun b ↦ by
    have hE : Measurable (fun u : Fin L → Fin W → ℝ ↦ u b) := measurable_pi_apply b
    have h := measurableSet_le (measurable_const (a := ε))
      ((((measurable_normalizedBlockShareIPR W).comp hE).sub_const 2).norm)
    simpa only [Real.norm_eq_abs, Function.comp_apply] using h

theorem blockCoordinateShareLaw_IPRBad_le (ε : ℝ) :
    blockCoordinateShareLaw W L (blockShareIPRBad ε) ≤
      (L : ℝ≥0∞) * sphericalCoordinateShareLaw W {u | ε ≤ |normalizedBlockShareIPR u - 2|} := by
  let E : Set (Fin W → ℝ) := {u | ε ≤ |normalizedBlockShareIPR u - 2|}
  have hE : MeasurableSet E := by
    have h := measurableSet_le (measurable_const (a := ε)) ((measurable_normalizedBlockShareIPR W).sub_const 2).norm
    simpa only [Real.norm_eq_abs, Function.comp_apply] using h
  let U (b : Fin L) := (fun u : Fin L → Fin W → ℝ ↦ u b) ⁻¹' E
  have hMap (b : Fin L) : blockCoordinateShareLaw W L (U b) = sphericalCoordinateShareLaw W E := by
    have h := measurePreserving_eval (fun _ : Fin L ↦ sphericalCoordinateShareLaw W) b
    exact h.measure_preimage hE.nullMeasurableSet
  change blockCoordinateShareLaw W L (⋃ b : Fin L, U b) ≤ _
  apply (measure_iUnion_fintype_le _ U).trans_eq
  simp_rw [hMap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem map_rightEigenpairIntensity_onlyCoordinateShares (hW : 0 < W) (hL : 4 ≤ L) :
    (rightEigenpairIntensity W L).map (fun p ↦ eigenlineCoordinateShares p.2) = blockCoordinateShareLaw W L := by
  have : IsProbabilityMeasure (rightEigenpairIntensity W L) :=
    isProbabilityMeasure_rightEigenpairIntensity hW (by omega)
  let f (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  have hf : Measurable f := measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hP : IsProbabilityMeasure ((rightEigenpairIntensity W L).map spectralAndBlockMasses) :=
    (Measure.isProbabilityMeasure_map_iff measurable_spectralAndBlockMasses.aemeasurable).mpr inferInstance
  change (rightEigenpairIntensity W L).map (Prod.snd ∘ f) = _
  rw [← Measure.map_map measurable_snd hf, show (rightEigenpairIntensity W L).map f = _ from
    map_rightEigenpairIntensity_blockCoordinateShares hW hL, Measure.map_snd_prod, measure_univ, one_smul]

def rightEigenlineShareFailure (ε : ℝ) : Set (EigenpairMark W L) :=
  (fun p ↦ eigenlineCoordinateShares p.2) ⁻¹' blockShareIPRBad ε

theorem measurableSet_rightEigenlineShareFailure (ε : ℝ) :
    MeasurableSet (rightEigenlineShareFailure (W := W) (L := L) ε) :=
  (measurable_eigenlineCoordinateShares.comp measurable_snd) (measurableSet_blockShareIPRBad ε)

theorem rightEigenpairIntensity_rightEigenlineShareFailure_le (hW : 0 < W) (hL : 4 ≤ L) (ε : ℝ) :
    rightEigenpairIntensity W L (rightEigenlineShareFailure ε) ≤
      (L : ℝ≥0∞) * sphericalCoordinateShareLaw W {u | ε ≤ |normalizedBlockShareIPR u - 2|} := by
  have hRead : Measurable (fun p : EigenpairMark W L ↦ eigenlineCoordinateShares p.2) :=
    measurable_eigenlineCoordinateShares.comp measurable_snd
  rw [rightEigenlineShareFailure, ← Measure.map_apply hRead (measurableSet_blockShareIPRBad ε),
    map_rightEigenpairIntensity_onlyCoordinateShares hW hL]
  exact blockCoordinateShareLaw_IPRBad_le ε

theorem markedSiteIPR_eq_siteIPRFromBlockShares_lineProjector (v : BandVector W L) :
    markedSiteIPR (lineProjector v) = siteIPRFromBlockShares (blockMass v) (eigenlineCoordinateShares (lineProjector v)) := by
  rw [markedSiteIPR_lineProjector, Fintype.sum_prod_type, siteIPRFromBlockShares]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigenlineCoordinateShares, lineProjector_apply_diag, markedBlockMass_lineProjector]
  by_cases hb : blockMass v b = 0
  · have hi : ‖v (b, i)‖ ^ 2 ≤ blockMass v b :=
      Finset.single_le_sum (f := fun j : Fin W ↦ ‖v (b, j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hb] at hi
    have he := le_antisymm hi (sq_nonneg _)
    rw [show ‖v (b, i)‖ ^ 4 = (‖v (b, i)‖ ^ 2) ^ 2 by ring, he, hb]
    norm_num
  · rw [div_pow]
    field_simp [hb]

theorem normalizedSiteIPR_sub_twoBlockIPR_eq (v : BandVector W L) :
    normalizedSiteIPR v - 2 * normalizedBlockIPR v =
      (L : ℝ) * ∑ b : Fin L, (blockMass v b) ^ 2 *
        (normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2) := by
  rw [normalizedSiteIPR, markedSiteIPR_eq_siteIPRFromBlockShares_lineProjector, normalizedBlockIPR,
    siteIPRFromBlockShares, Nat.cast_mul]
  simp only [normalizedBlockShareIPR, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [show ∀ (b : Fin L) (x : ℝ), blockMass v b ^ 2 * ((W : ℝ) * x) =
    (W : ℝ) * (blockMass v b ^ 2 * x) by intro b x; ring]
  rw [← Finset.mul_sum]
  ring

theorem abs_normalizedSiteIPR_sub_twoBlockIPR_le {v : BandVector W L} {ε : ℝ}
    (hShare : ∀ b, |normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2| ≤ ε) :
    |normalizedSiteIPR v - 2 * normalizedBlockIPR v| ≤ ε * normalizedBlockIPR v := by
  rw [normalizedSiteIPR_sub_twoBlockIPR_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  let d (b : Fin L) := normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2
  have hBound (b : Fin L) : |blockMass v b ^ 2 * d b| ≤ blockMass v b ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hShare b) (sq_nonneg _)
  calc
    _ ≤ (L : ℝ) * ∑ b : Fin L, |blockMass v b ^ 2 * d b| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (L : ℝ) * ∑ b : Fin L, blockMass v b ^ 2 * ε :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hBound b) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, normalizedBlockIPR]; ring

theorem abs_normalizedSiteIPR_sub_two_le_of_flat {v : BandVector W L} (hL : 0 < L) (hv : totalMass v = 1)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hFlat : relativeBlockError v ≤ η)
    (hShare : ∀ b, |normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2| ≤ η) :
    |normalizedSiteIPR v - 2| ≤ 4 * η := by
  obtain ⟨hB₀, hB₁⟩ := normalizedBlockIPR_bounds hL hv hη hFlat
  have hDiff := abs_normalizedSiteIPR_sub_twoBlockIPR_le hShare
  have hEta2 : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  have hA : η * normalizedBlockIPR v ≤ 2 * η := by
    apply (mul_le_mul_of_nonneg_left (show normalizedBlockIPR v ≤ 2 by linarith) hη).trans_eq
    ring
  have hT : |2 * normalizedBlockIPR v - 2| ≤ 2 * η := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith [abs_sub_le (normalizedSiteIPR v) (2 * normalizedBlockIPR v) 2]


theorem measure_rightBad_siteIPR_le (hW : 0 < W) (hL : 4 ≤ L) (δ : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    matrixLaw W L (rightBad δ (fun v ↦ |normalizedSiteIPR v - 2|) (4 * η)) ≤
      matrixLaw W L (bad δ relativeBlockError η) +
        ((W * L : ℕ) : ℝ≥0∞) * ((L : ℝ≥0∞) *
          sphericalCoordinateShareLaw W {u | η ≤ |normalizedBlockShareIPR u - 2|}) := by
  let S := rightEigenlineShareFailure (W := W) (L := L) η
  let E := {A : BandMatrix W L | ∃ j, indexedRightEigenpair j A ∈ S}
  let F := bad δ (relativeBlockError (W := W) (ℓ := L)) η
  have hS : MeasurableSet S := measurableSet_rightEigenlineShareFailure η
  have hL' : 0 < L := by omega
  have hCover : ∀ᵐ A ∂matrixLaw W L, A ∈ rightBad δ (fun v ↦ |normalizedSiteIPR v - 2|) (4 * η) →
      A ∈ F ∪ E := by
    filter_upwards [ae_charpoly_separable (ℓ := L) hW] with A hSep
    rintro ⟨z, hz, v, hv, hEig, hIPR⟩
    by_cases hF : A ∈ F
    · exact Or.inl hF
    right
    have hFlat : relativeBlockError v ≤ η := by
      by_contra! h
      exact hF (mem_bad_iff.mpr ⟨z, hz, v, hv, Or.inl hEig, h⟩)
    have hRoot := (exists_unit_rightEigenpair_iff_isRoot A z).mp ⟨v, hv, hEig⟩
    have hMem := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot
    obtain ⟨j, hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp hMem
    obtain ⟨w, hw, hWLine, hP⟩ := orderedRightLine_spec hSep j
    rw [hj] at hWLine
    have hJ : indexedRightEigenpair j A = (z, lineProjector v) :=
      Prod.ext hj (hP.trans (rightEigenpair_lineProjector_unique hSep hw hv hWLine hEig))
    refine ⟨j, ?_⟩
    rw [hJ]
    by_contra hBad
    have hGood (b : Fin L) : |normalizedBlockShareIPR (eigenlineCoordinateShares (lineProjector v) b) - 2| ≤ η := by
      by_contra! h
      exact hBad (mem_iUnion.mpr ⟨b, h.le⟩)
    exact hIPR.not_ge (abs_normalizedSiteIPR_sub_two_le_of_flat hL' hv hη hη₁ hFlat hGood)
  have hE : matrixLaw W L E ≤ rightEigenpairCountingMeasure W L S := by
    have hEq : E = ⋃ j, (indexedRightEigenpair j) ⁻¹' S := by ext A; simp [E]
    rw [hEq, rightEigenpairCountingMeasure, Measure.finsetSum_apply]
    simpa only [Measure.map_apply (measurable_indexedRightEigenpair _) hS] using
      (measure_iUnion_fintype_le (matrixLaw W L) (fun j ↦ (indexedRightEigenpair j) ⁻¹' S))
  rw [rightEigenpairCountingMeasure_eq hW hL'] at hE
  exact (measure_mono_ae hCover).trans ((measure_union_le F E).trans
    (add_le_add le_rfl (hE.trans (mul_le_mul_of_nonneg_left
      (rightEigenpairIntensity_rightEigenlineShareFailure_le hW hL η) zero_le))))

theorem theorem1_1_normalizedSiteIPR_two (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hStrong : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    HasPolynomialTail W L D (fun _ ↦ bad δ (fun v ↦ |normalizedSiteIPR v - 2|) ε) := by
  let η : ℝ := min 1 (ε / 4)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : 4 * η ≤ ε := by have := min_le_right (1 : ℝ) (ε / 4); dsimp [η]; linarith
  let N (n : ℕ) : ℝ := ((W n * L n : ℕ) : ℝ)
  have hNPos n : 0 < N n := by
    change 0 < ((W n * L n : ℕ) : ℝ)
    exact_mod_cast Nat.mul_pos (hW n) (by have := hL n; omega : 0 < L n)
  have hNLog : ∀ᶠ n in atTop, 1 ≤ Real.log (N n) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).eventually_ge_atTop 1
  have hNW : ∀ᶠ n in atTop, N n ≤ (W n : ℝ) ^ 2 := by
    filter_upwards [hNLog, hStrong.eventually_ge_atTop 1] with n hLog hRatio
    have hPos : 0 < N n * Real.log (N n) := mul_pos (hNPos n) (zero_lt_one.trans_le hLog)
    change 1 ≤ (W n : ℝ) ^ 2 / (N n * Real.log (N n)) at hRatio
    exact (le_mul_of_one_le_right (hNPos n).le hLog).trans
      (by simpa only [one_mul] using (le_div_iff₀ hPos).mp hRatio)
  have hWide : Tendsto W atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hNW, hN.eventually_ge_atTop (M * M)] with n hNw hM
    have hh : W n * L n ≤ W n * W n := by
      exact_mod_cast (show ((W n * L n : ℕ) : ℝ) ≤ (W n : ℝ) * W n by simpa only [N, pow_two] using hNw)
    exact Nat.mul_self_le_mul_self_iff.mp (hM.trans hh)
  let K := 2 * (D + 2)
  have hShape := ((eventually_measureReal_sphericalCoordinateShareLaw_IPR_abs_ge_le_rpow hη K)
    : ∀ᶠ w : ℕ in atTop, _).filter_mono hWide
  obtain ⟨C, hC, hFlat⟩ := (theorem1_1 W L δ D hW hL hN hδ hδ' hD).2 hStrong η hη
  refine ⟨2 * (C + 1), by positivity, ?_⟩
  filter_upwards [hNW, hShape, hFlat] with n hNn hS hF
  have hWn : 0 < (W n : ℝ) := by exact_mod_cast hW n
  have hNn' := hNPos n
  have hWL : (L n : ℝ) ≤ N n := by
    change (L n : ℝ) ≤ ((W n * L n : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left (L n) (hW n)
  have hScale : (W n : ℝ) ^ (-K) ≤ N n ^ (-(D + 2)) := by
    have h := Real.rpow_le_rpow_of_nonpos hNn' hNn (by linarith : -(D + 2) ≤ 0)
    rw [← Real.rpow_natCast_mul hWn.le 2] at h
    convert h using 2
    push_cast
    dsimp [K]
    ring
  have hTail : sphericalCoordinateShareLaw (W n) {u | η ≤ |normalizedBlockShareIPR u - 2|} ≤
      ENNReal.ofReal (N n ^ (-(D + 2))) := by
    have h := ENNReal.ofReal_le_ofReal (hS.trans hScale)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have hTerm : ((W n * L n : ℕ) : ℝ≥0∞) * ((L n : ℝ≥0∞) *
      sphericalCoordinateShareLaw (W n) {u | η ≤ |normalizedBlockShareIPR u - 2|}) ≤
        ENNReal.ofReal (N n ^ (-D)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTail zero_le) zero_le).trans ?_
    rw [← ENNReal.ofReal_natCast (W n * L n), ← ENNReal.ofReal_natCast (L n),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change N n * ((L n : ℝ) * N n ^ (-(D + 2))) ≤ N n ^ (-D)
    calc
      _ ≤ N n * (N n * N n ^ (-(D + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWL (by positivity)) hNn'.le
      _ = _ := by
        rw [← mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hNn']
        congr 1
        ring
  have hIncl : bad δ (fun v : BandVector (W n) (L n) ↦ |normalizedSiteIPR v - 2|) ε ⊆
      bad δ (fun v ↦ |normalizedSiteIPR v - 2|) (4 * η) := by
    intro A hA
    obtain ⟨z, hz, v, hv, hEig, hBad⟩ := mem_bad_iff.mp hA
    exact mem_bad_iff.mpr ⟨z, hz, v, hv, hEig, hηε.trans_lt hBad⟩
  have hFlatBound : matrixLaw (W n) (L n) (bad δ relativeBlockError η) ≤ ENNReal.ofReal (C * N n ^ (-D)) := by
    apply (measure_mono ?_).trans hF
    intro A hA
    rw [mem_bad_iff] at hA ⊢
    obtain ⟨z, hz, v, hv, hEig, hB⟩ := hA
    exact ⟨z, hz, v, hv, hEig, lt_max_of_lt_right (sub_pos.mpr hB)⟩
  calc
    _ ≤ 2 * matrixLaw (W n) (L n) (rightBad δ (fun v ↦ |normalizedSiteIPR v - 2|) (4 * η)) :=
      (measure_mono hIncl).trans (measure_bad_le_twice_rightBad
        ((continuous_normalizedSiteIPR.sub continuous_const).abs))
    _ ≤ 2 * (ENNReal.ofReal (C * N n ^ (-D)) + ENNReal.ofReal (N n ^ (-D))) :=
      mul_le_mul_of_nonneg_left ((measure_rightBad_siteIPR_le (hW n) (hL n) δ hη.le hη₁).trans
        (add_le_add hFlatBound hTerm)) zero_le
    _ = ENNReal.ofReal (2 * (C + 1) * N n ^ (-D)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring


theorem theorem1_1_normalizedSiteIPR_two_vanishingError (W L : ℕ → ℕ) (δ D : ℝ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 < D)
    (hStrong : Tendsto (fun n ↦ (W n : ℝ) ^ 2 /
      (((W n * L n : ℕ) : ℝ) * Real.log ((W n * L n : ℕ) : ℝ))) atTop atTop) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, matrixLaw (W n) (L n) (bad δ (fun v ↦ |normalizedSiteIPR v - 2|) (ε n)) ≤
        ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D)) := by
  refine exists_vanishing_error_eventually (p := fun n ε ↦
    matrixLaw (W n) (L n) (bad δ (fun v ↦ |normalizedSiteIPR v - 2|) ε) ≤
      ENNReal.ofReal (((W n * L n : ℕ) : ℝ) ^ (-D))) ?_
  intro ε hε
  exact polynomialTail_succ_eventually_one W L D hN
    (theorem1_1_normalizedSiteIPR_two W L δ (D + 1) hW hL hN hδ hδ' (by positivity) hStrong ε hε)

end NHBandPoisson
