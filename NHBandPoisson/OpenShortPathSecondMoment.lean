module

public import NHBandPoisson.OpenRegularSecondMoment
public import NHBandPoisson.OpenShortPathIrregularBound
public import NHBandPoisson.PinnedWeightShortBoxReduction

/-! The second inverse-mark estimate for ordinary Gaussian paths
of polynomial length, and its implication for the Poisson limit. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

theorem boxMarkedDensity_add (P : BoxEntrySupport W L) [DecidablePred P]
    {F G : ℂ × BandMatrix W L → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (z : ℂ) :
    boxMarkedDensity P (fun p ↦ F p+G p) z=boxMarkedDensity P F z+boxMarkedDensity P G z := by
  have hRow (i : Site W L) :
      boxRowMarkedDensity P i (fun p ↦ F p+G p) z=
        boxRowMarkedDensity P i F z+boxRowMarkedDensity P i G z := by
    let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
    let μ := ((Measure.pi (fun _ : BoxRowExterior P i ↦ entryLaw W)).prod ν).map
      (assembleSplitBoxRow P i)
    have h (H : ℂ × BandMatrix W L → ℝ≥0∞) (hH : Measurable H) :=
      boxRowMarkedDensity_eq_lintegral_pinnedBox P i z μ rfl hH
    rw [h (fun p ↦ F p+G p) (hF.add hG),h F hF,h G hG]
    have hSplit (p : BandMatrix W L × (BoxRowColumns P i → ℂ)) :
        boxPinnedMarkedIntegrand P i z (fun x ↦ F x+G x) p.1 p.2 =
          boxPinnedMarkedIntegrand P i z F p.1 p.2 + boxPinnedMarkedIntegrand P i z G p.1 p.2 := by
      simp only [boxPinnedMarkedIntegrand,mul_add]
    rw [lintegral_congr hSplit,lintegral_add_left (measurable_boxPinnedMarkedIntegrand P i z hF)]
  unfold boxMarkedDensity
  simp only [hRow,Finset.sum_add_distrib,mul_add]

theorem boxMarkedDensity_mono (P : BoxEntrySupport W L) [DecidablePred P]
    {F G : ℂ × BandMatrix W L → ℝ≥0∞} (h : F≤G) (z : ℂ) :
    boxMarkedDensity P F z≤boxMarkedDensity P G z := by
  unfold boxMarkedDensity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le
  unfold boxRowMarkedDensity
  apply lintegral_mono
  intro x
  unfold gaussianRowMarkedIntensity
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun ξ ↦ h _) zero_le

theorem openSecondInverseMarkDensity_eq_regular_add_irregular (w n : ℕ) (c : ℝ) (z : ℂ) :
    openSecondInverseMarkDensity (w+2) (n+1) z=
      openRegularSecondMoment w n c z+openIrregularSecondMoment (w+1) n c z := by
  let P : BoxEntrySupport (w+2) (n+1) := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let H := boxSpectralInversePowerMark (W:=w+2) (ℓ:=n+1) OpenAdjacent 2
  let F p := H p*openRegularRightTest w n c p
  let G p := H p*openIrregularRightTest (w+1) n c p
  have hH : Measurable H := measurable_boxSpectralInversePowerMark OpenAdjacent 2
  have hF : Measurable F := hH.mul (measurable_openRegularRightTest w n c)
  have hG : Measurable G := hH.mul (measurable_openIrregularRightTest (w+1) n c)
  have h : (fun p ↦ F p+G p)=H := by
    funext p
    exact (mul_add _ _ _).symm.trans (by rw [openRegularRightTest_add_irregular,mul_one])
  change boxMarkedDensity P H z=boxMarkedDensity P F z+boxMarkedDensity P G z
  rw [← boxMarkedDensity_add P hF hG,h]

theorem openIrregularSecondMoment_mono (k n : ℕ) {c d : ℝ} (h : c≤d) (z : ℂ) :
    openIrregularSecondMoment k n c z≤openIrregularSecondMoment k n d z := by
  apply boxMarkedDensity_mono
  intro p
  apply mul_le_mul_of_nonneg_left _ zero_le
  change openIrregularProfileTest n c (p.1,openRightAdjugateProfile k n p)≤
    openIrregularProfileTest n d (p.1,openRightAdjugateProfile k n p)
  let q := (p.1,openRightAdjugateProfile k n p)
  change openIrregularProfileTest n c q≤openIrregularProfileTest n d q
  unfold openIrregularProfileTest
  apply Set.indicator_le_indicator_of_subset
  · intro q hq hd
    exact hq ⟨hd.1,fun j ↦ h.trans (hd.2 j)⟩
  · exact zero_le

theorem ae_open_pinnedWeightSum_le_of_secondInverseMarkDensity {δ C : ℝ}
    (hW : 0<W) (hL : 0<L) (hC : 0≤C)
    (h : ∀ᵐ z : ℂ ∂volume, z∈bulk δ → openSecondInverseMarkDensity W L z≤ENNReal.ofReal C) :
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      (∑ a : Site W L, pinnedWeightMean OpenAdjacent (openMatrixLaw W L) a 2 z)≤C*W*L := by
  let N := ((W*L:ℕ):ℝ≥0∞)
  have hN : N≠0 := by simp [N,hW.ne',hL.ne']
  have hN' : N≠⊤ := ENNReal.natCast_ne_top _
  have hEq := eventually_all.mpr (fun (i : Site W L) ↦
    ae_boxRowInverseWeightDensity_eq_pinnedWeightMean OpenAdjacent (openMatrixLaw W L) hW
      (fun _ ↦ Or.inl rfl) i 2 (ae_openCharpoly_separable hW)
      (ae_openCharpoly_coprime_principalMinors hW) (openMatrixLaw_eq_map_splitBoxRow W L i))
  filter_upwards [hEq,h] with z hz hZ hzδ
  have hBound := hZ hzδ
  change N⁻¹*(∑ i,boxRowInverseWeightDensity OpenAdjacent i 2 z)≤_ at hBound
  simp_rw [hz,← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ pinnedWeightMean_nonneg _ _ _ _ _)] at hBound
  have hB := mul_le_mul_of_nonneg_left hBound (show 0≤N from zero_le)
  rw [← mul_assoc,ENNReal.mul_inv_cancel hN hN',one_mul] at hB
  have hScale : N*ENNReal.ofReal C=ENNReal.ofReal (C*W*L) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg W)),ENNReal.ofReal_mul hC,
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    unfold N
    push_cast
    ring
  rw [hScale] at hB
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB

theorem exists_openShortPathPinnedSecondBound {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C≥0, ∃ R : ℕ, 0<R ∧ OpenShortPathPinnedSecondBound δ C R := by
  obtain ⟨R₀,W₀,c,D,hc,hD,hIrregular⟩ := exists_openShortPathIrregularBound hδ hδ'.le
  let d := min c 1
  have hd : 0<d := lt_min hc zero_lt_one
  have hd' : d≤1 := min_le_right _ _
  obtain ⟨E,hE,hRegular⟩ := exists_openRegularSecondMoment_le hd hd'
  obtain ⟨B,hB⟩ := exists_nat_gt (4/d)
  let U := max 2 (max W₀ B)
  obtain ⟨S,hS,hSmall⟩ := exists_boxSecondInverseMark_le_boundedWidths hδ hδ'.le U
  let C := max S (E+D)
  let R := max 1 R₀
  have hC : 0≤C := hS.le.trans (le_max_left _ _)
  have hR : 0<R := Nat.zero_lt_of_lt (le_max_left 1 R₀)
  refine ⟨C,hC,R,hR,?_⟩
  intro W L hW hL hLength
  have hL' : 0<L := hR.trans_le hL
  apply ae_open_pinnedWeightSum_le_of_secondInverseMarkDensity hW hL' hC
  by_cases hU : W≤U
  · filter_upwards [(hSmall W hW hU).1 L hL'] with z hz hzδ
    exact (hz hzδ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h' : U≤W := (lt_of_not_ge hU).le
  have hW₂ : 2≤W := (le_max_left _ _).trans h'
  have hWidth : W₀≤W := (le_max_left _ _).trans ((le_max_right _ _).trans h')
  have hB' : B≤W := (le_max_right _ _).trans ((le_max_right _ _).trans h')
  have hReal : 4/d≤(W:ℝ) := hB.le.trans (by exact_mod_cast hB')
  have hR₀ : R₀≤L := (le_max_right _ _).trans hL
  obtain ⟨w,rfl⟩ : ∃ w, W=w+2 := ⟨W-2,by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, L=n+1 := ⟨L-1,by omega⟩
  have hReal' : 4/d≤(w+2:ℝ) := by exact_mod_cast hReal
  filter_upwards [hRegular w n hReal' δ hδ.le, hIrregular (w+1) n hR₀ hWidth hLength]
    with z hz hz' hzδ
  rw [openSecondInverseMarkDensity_eq_regular_add_irregular w n d]
  refine (add_le_add (hz hzδ) ((openIrregularSecondMoment_mono _ _ (min_le_left _ _) z).trans (hz' hzδ))).trans ?_
  rw [← ENNReal.ofReal_add hE hD.le]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- The width-uniform inverse-mark moments of Proposition 5.1. -/
theorem exists_secondInverseMarkBounds {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C≥0, ∃ B≥0, ∃ M : ℕ, 0<M ∧
      OpenSecondInverseMarkBound δ C M ∧ ReferenceRingSecondInverseMarkBound δ C B := by
  obtain ⟨C,hC,R,hR,h⟩ := exists_openShortPathPinnedSecondBound hδ hδ'
  obtain ⟨C',hC',B,hB,hOpen,hRing⟩ :=
    exists_inverseMarkBounds_of_shortPathPinnedBound hδ hδ'.le hC hR h
  exact ⟨C',hC',B,hB,R,hR,hOpen,hRing⟩

/-- The uniform density bounds of Proposition 5.1 and the disk
multiple-hit estimate of Lemma 5.2. -/
theorem exists_poissonDensityAndMultipleHitEstimates {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C≥0, ∃ B≥0, ∃ D≥0, ∃ M : ℕ,
      ReferenceRingDensityUpper δ C B ∧ OpenBulkDensityUpper δ C M ∧
        OpenDiskMultipleHitBound δ D M :=
  exists_poissonDensityAndMultipleHitEstimates_of_pairAverage_and_inverseMoments
    exists_openMarkedPairLocalAverage (fun _ ↦ exists_secondInverseMarkBounds) δ hδ hδ'

/-- The Poisson limit with just the circular-law bulk density input. -/
theorem theorem1_4_of_bulkLower
    (hLower : ∀ δ : ℝ, 0<δ → δ<1 →
      ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z) :
    Theorem1_4 :=
  theorem1_4_of_density_and_multipleHits hLower (fun _ ↦ exists_poissonDensityAndMultipleHitEstimates)

end NHBandPoisson
