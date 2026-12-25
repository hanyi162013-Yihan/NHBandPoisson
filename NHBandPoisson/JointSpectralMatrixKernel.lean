module

public import NHBandPoisson.BoxSpectralSlice
public import NHBandPoisson.OpenPointwiseProfileLaw
public import NHBandPoisson.RingPointwiseProfileIntegral

/-! The marked row measure and the probability law of the matrix at its
prescribed spectral point. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def boxUnmarkedSpectralSlice (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (z : ℂ) :
    Measure (BandMatrix W ℓ) :=
  (boxSigma (fun p ↦ R p.1.1 p.2.1) z).withDensity (fun A ↦ (boxTotalSpectralMark R A z)⁻¹)

theorem measurable_boxUnmarkedSpectralSlice (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Measurable (boxUnmarkedSpectralSlice (W:=W) R) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let H (p : ℂ × BandMatrix W ℓ) := (boxTotalSpectralMark R p.2 p.1)⁻¹
  have hH : Measurable H := (measurable_boxTotalSpectralMark R).inv
  unfold boxUnmarkedSpectralSlice
  change Measurable (fun z ↦ (boxSigma P z).withDensity (fun A ↦ H (z,A)))
  exact measurable_boxSigma_withDensity P hH

theorem boxUnmarkedSpectralSlice_univ (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (z : ℂ) :
    boxUnmarkedSpectralSlice (W:=W) R z Set.univ=
      boxMarkedDensity (W:=W) (fun p ↦ R p.1.1 p.2.1) (boxSpectralInversePowerMark R 1) z := by
  unfold boxUnmarkedSpectralSlice
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  let H (p : ℂ × BandMatrix W ℓ) := (boxTotalSpectralMark R p.2 p.1)⁻¹
  have hH : Measurable H := (measurable_boxTotalSpectralMark R).inv
  have he : boxSpectralInversePowerMark (W:=W) R 1=H := by
    funext p
    exact pow_one _
  rw [he]
  exact lintegral_boxSigma (fun p ↦ R p.1.1 p.2.1) z hH

/-- A probability version on the spectral matrix slice. The exceptional
parameters with zero or infinite raw mass use a point mass. -/
noncomputable def boxSpectralMatrixLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (z : ℂ) :
    Measure (BandMatrix W ℓ) :=
  let μ := boxUnmarkedSpectralSlice (W:=W) R z
  let m := μ Set.univ
  if m≠0 ∧ m≠⊤ then m⁻¹ • μ else Measure.dirac 0

theorem measurable_boxSpectralMatrixLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Measurable (boxSpectralMatrixLaw (W:=W) R) := by
  let μ := boxUnmarkedSpectralSlice (W:=W) R
  let m (z : ℂ) := μ z Set.univ
  let U := {z | m z≠0 ∧ m z≠⊤}
  have hμ : Measurable μ := measurable_boxUnmarkedSpectralSlice R
  have hm : Measurable m := (Measure.measurable_coe MeasurableSet.univ).comp hμ
  have hU : MeasurableSet U := (measurableSet_eq_fun hm measurable_const).compl.inter
    (measurableSet_eq_fun hm measurable_const).compl
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have h : Measurable (fun z ↦ (m z)⁻¹*μ z S) :=
    hm.inv.mul ((Measure.measurable_coe hS).comp hμ)
  have he (z : ℂ) : (boxSpectralMatrixLaw (W:=W) R z) S=
      if z∈U then (m z)⁻¹*μ z S else (Measure.dirac (0:BandMatrix W ℓ)) S := by
    unfold boxSpectralMatrixLaw
    by_cases hz : z∈U
    · have h' : m z≠0 ∧ m z≠⊤ := hz
      rw [ite_eq_left hz,ite_eq_left h',Measure.smul_apply,smul_eq_mul]
    · have h' : ¬(m z≠0 ∧ m z≠⊤) := hz
      rw [ite_eq_right hz,ite_eq_right h']
  simp_rw [he]
  exact Measurable.ite hU h measurable_const

theorem isProbabilityMeasure_boxSpectralMatrixLaw (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (z : ℂ) :
    IsProbabilityMeasure (boxSpectralMatrixLaw (W:=W) R z) := by
  unfold boxSpectralMatrixLaw
  dsimp only
  split_ifs with h
  · constructor
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h.1 h.2]
  · infer_instance

noncomputable def boxSpectralMatrixKernel (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Kernel ℂ (BandMatrix W ℓ) :=
  ⟨boxSpectralMatrixLaw R,measurable_boxSpectralMatrixLaw R⟩

instance (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    IsMarkovKernel (boxSpectralMatrixKernel (W:=W) R) :=
  ⟨isProbabilityMeasure_boxSpectralMatrixLaw R⟩

theorem boxUnmarkedSpectralSlice_eq_smul_kernel (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) {d : ℝ≥0∞} (hd : boxUnmarkedSpectralSlice (W:=W) R z Set.univ=d)
    (h₀ : d≠0) (h₁ : d≠⊤) :
    boxUnmarkedSpectralSlice (W:=W) R z=d • boxSpectralMatrixKernel R z := by
  change _=d • boxSpectralMatrixLaw R z
  unfold boxSpectralMatrixLaw
  dsimp only
  rw [hd,ite_eq_left ⟨h₀,h₁⟩,smul_smul,ENNReal.mul_inv_cancel h₀ h₁,one_smul]

set_option maxHeartbeats 1450000 in
theorem ae_boxUnmarkedSpectralSlice_univ_eq (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b) (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : ∀ i,μ=(boxRowSliceSource (fun p ↦ R p.1.1 p.2.1) i).map
      (assembleSplitBoxRow (fun p ↦ R p.1.1 p.2.1) i))
    {d : ℂ → ℝ≥0∞} (hd : Measurable d)
    (hD : ∀ F : ℂ → ℝ≥0∞, Measurable F →
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ z,F z ∂expectedSpectrum μ)=∫⁻ z,d z*F z) :
    (fun z ↦ boxUnmarkedSpectralSlice (W:=W) R z Set.univ)=ᵐ[(volume : Measure ℂ)] d := by
  have hM : Measurable (fun z ↦ boxUnmarkedSpectralSlice (W:=W) R z Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (measurable_boxUnmarkedSpectralSlice R)
  apply ae_eq_of_lintegral_mul_spectralTest_eq hM hd
  intro F hF
  simp_rw [boxUnmarkedSpectralSlice_univ]
  rw [← hD F hF]
  exact (lintegral_expectedSpectrum_inverseWeight R hW hℓ hR μ hS hC hμ F hF).symm

theorem ae_ringSpectralSlice_univ (hW : 0<W) (hℓ : 4≤ℓ) :
    (fun z ↦ boxUnmarkedSpectralSlice (W:=W) (ℓ:=ℓ) Adjacent z Set.univ)=ᵐ[(volume : Measure ℂ)]
      finiteRingDensity W ℓ :=
  ae_boxUnmarkedSpectralSlice_univ_eq Adjacent hW (by omega) (fun _ ↦ Or.inl rfl)
    (matrixLaw W ℓ) (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ) ((measurable_gaussianSpectrumDensity (centeredRingLaw W ℓ) _).const_mul _)
    (fun F hF ↦ (lintegral_finiteRingDensity_mul_test_eq hW (by omega) F hF).symm)

theorem ae_openSpectralSlice_univ (hW : 0<W) (hℓ : 0<ℓ) :
    (fun z ↦ boxUnmarkedSpectralSlice (W:=W) (ℓ:=ℓ) OpenAdjacent z Set.univ)=ᵐ[(volume : Measure ℂ)]
      finiteOpenDensity W ℓ :=
  ae_boxUnmarkedSpectralSlice_univ_eq OpenAdjacent hW hℓ (fun _ ↦ Or.inl rfl)
    (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ) ((measurable_gaussianSpectrumDensity (centeredOpenLaw W ℓ) _).const_mul _)
    (fun F hF ↦ (lintegral_finiteOpenDensity_mul_test_eq hW hℓ F hF).symm)

set_option maxHeartbeats 700000 in
theorem lintegral_boxUnmarkedSpectralSlice (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ A,H (z,A) ∂boxUnmarkedSpectralSlice R z)=
      boxMarkedDensity (fun p ↦ R p.1.1 p.2.1)
        (fun p ↦ boxSpectralInversePowerMark R 1 p*H p) z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let M (p : ℂ × BandMatrix W ℓ) := (boxTotalSpectralMark R p.2 p.1)⁻¹
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (z,A)
  have hM : Measurable M := (measurable_boxTotalSpectralMark R).inv
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (T A)) := hH.comp hT
  have hMz : Measurable (fun A : BandMatrix W ℓ ↦ M (T A)) := hM.comp hT
  have hm : Measurable (fun p : ℂ × BandMatrix W ℓ ↦ M p*H p) := hM.mul hH
  have he : boxSpectralInversePowerMark (W:=W) R 1=M := by
    funext p
    exact pow_one _
  change (∫⁻ A,H (T A) ∂(boxSigma P z).withDensity (fun A ↦ M (T A)))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hMz hHz,he]
  exact lintegral_boxSigma P z hm

set_option maxHeartbeats 1600000 in
theorem lintegral_boxSpectralMatrixKernel
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b) (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : ∀ i,μ=(boxRowSliceSource (fun p ↦ R p.1.1 p.2.1) i).map
      (assembleSplitBoxRow (fun p ↦ R p.1.1 p.2.1) i))
    {d : ℂ → ℝ≥0∞}
    (hd : (fun z ↦ boxUnmarkedSpectralSlice (W:=W) R z Set.univ)=ᵐ[(volume : Measure ℂ)] d)
    (h₀ : ∀ z,d z≠0) (h₁ : ∀ z,d z≠⊤)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂μ)=
      ∫⁻ z,d z*∫⁻ A,H (z,A) ∂boxSpectralMatrixKernel R z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let G (p : ℂ × BandMatrix W ℓ) := boxSpectralInversePowerMark R 1 p*H p
  have hG : Measurable G := (measurable_boxSpectralInversePowerMark R 1).mul hH
  have hRhs := lintegral_boxUnweightedMatrixMark R hW hℓ hR μ hS hC hμ hH
    (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [mul_one] at hRhs
  have hSum : Measurable (fun z ↦ ∑ i,boxRowMarkedDensity P i G z) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i hG)
  rw [hRhs,← lintegral_const_mul _ hSum]
  apply lintegral_congr_ae
  filter_upwards [hd] with z hz
  change boxMarkedDensity P G z=d z*(∫⁻ A,H (z,A) ∂boxSpectralMatrixKernel R z)
  rw [← lintegral_boxUnmarkedSpectralSlice R z hH,
    boxUnmarkedSpectralSlice_eq_smul_kernel R z hz (h₀ z) (h₁ z),lintegral_smul_measure,smul_eq_mul]

theorem lintegral_ringSpectralMatrixKernel (hW : 0<W) (hℓ : 4≤ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂matrixLaw W ℓ)=
      ∫⁻ z,finiteRingDensity W ℓ z*∫⁻ A,H (z,A) ∂boxSpectralMatrixKernel Adjacent z :=
  lintegral_boxSpectralMatrixKernel Adjacent hW (by omega) (fun _ ↦ Or.inl rfl)
    (matrixLaw W ℓ) (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ) (ae_ringSpectralSlice_univ hW hℓ)
    (fun z ↦ by
      unfold finiteRingDensity
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        (gaussianSpectrumDensity_pos _ hW (by omega) (traceShiftVariance_pos hW (by omega)) z).ne')
    (finiteRingDensity_ne_top hW (by omega)) hH

theorem lintegral_openSpectralMatrixKernel (hW : 0<W) (hℓ : 0<ℓ)
    {H : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂openMatrixLaw W ℓ)=
      ∫⁻ z,finiteOpenDensity W ℓ z*∫⁻ A,H (z,A) ∂boxSpectralMatrixKernel OpenAdjacent z :=
  lintegral_boxSpectralMatrixKernel OpenAdjacent hW hℓ (fun _ ↦ Or.inl rfl)
    (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ) (ae_openSpectralSlice_univ hW hℓ)
    (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne') (finiteOpenDensity_ne_top hW hℓ) hH

set_option maxHeartbeats 1900000 in
theorem ae_boxSigma_spectralRegular (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hR : ∀ b,R b b) (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : ∀ i,μ=(boxRowSliceSource (fun p ↦ R p.1.1 p.2.1) i).map
      (assembleSplitBoxRow (fun p ↦ R p.1.1 p.2.1) i)) :
    ∀ᵐ z : ℂ ∂volume,
      ∀ᵐ A ∂boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z,
        (z,A)∈boxSpectralRegularSet W ℓ := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let S := boxSpectralRegularSet W ℓ
  let B : ℂ × BandMatrix W ℓ → ℝ≥0∞ := Sᶜ.indicator 1
  have hB : Measurable B := measurable_const.indicator (measurableSet_boxSpectralRegularSet W ℓ).compl
  have hz : (∫⁻ z,boxMarkedDensity P B z)=0 := by
    rw [← lintegral_boxMarkedSpectralSum P μ hB
      (fun i ↦ lintegral_boxRowMarkedSpectralSum P hW i (hR _) μ (hμ i) hS hB)]
    have hSum : Measurable (boxMarkedSpectralSum P B) :=
      measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedSpectralSum P i hB))
    apply (lintegral_eq_zero_iff hSum).mpr
    filter_upwards [hS,hC] with A hSA hCA
    have h₀ (j : Fin (Fintype.card (Site W ℓ))) : B (orderedEigenvalues A j,A)=0 :=
      Set.indicator_of_notMem (by
        simpa only [Set.mem_compl_iff,not_not] using mem_boxSpectralRegularSet_orderedEigenvalues A hSA hCA j) _
    simp [boxMarkedSpectralSum,boxRowMarkedSpectralSum,h₀]
  have hD : Measurable (boxMarkedDensity P B) :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦ measurable_boxRowMarkedDensity P i hB))
  filter_upwards [(lintegral_eq_zero_iff hD).mp hz] with z hZ
  have hF : Measurable (fun A : BandMatrix W ℓ ↦ B (z,A)) :=
    hB.comp (measurable_const.prodMk measurable_id)
  have hI := lintegral_boxSigma P z hB
  rw [show boxMarkedDensity P B z=0 from hZ] at hI
  filter_upwards [(lintegral_eq_zero_iff hF).mp hI] with A hA
  by_contra hn
  have hOne : B (z,A)=1 := Set.indicator_of_mem hn _
  exact one_ne_zero (hOne.symm.trans hA)

set_option maxHeartbeats 1350000 in
/-- The row-averaged measure is the joint spectral law weighted by the
total projector mark, at almost every spectral point. -/
theorem ae_boxSigma_eq_weighted_kernel (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (hℓ : 0<ℓ) (hR : ∀ b,R b b) (μ : Measure (BandMatrix W ℓ))
    (hS : ∀ᵐ A ∂μ,A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ,∀ i,IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : ∀ i,μ=(boxRowSliceSource (fun p ↦ R p.1.1 p.2.1) i).map
      (assembleSplitBoxRow (fun p ↦ R p.1.1 p.2.1) i))
    {d : ℂ → ℝ≥0∞}
    (hd : (fun z ↦ boxUnmarkedSpectralSlice (W:=W) R z Set.univ)=ᵐ[(volume : Measure ℂ)] d)
    (h₀ : ∀ z,d z≠0) (h₁ : ∀ z,d z≠⊤) :
    ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) z=
        d z • (boxSpectralMatrixKernel R z).withDensity (fun A ↦ boxTotalSpectralMark R A z) := by
  filter_upwards [hd,ae_boxSigma_spectralRegular R hW hR μ hS hC hμ] with z hz hReg
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let S := boxSigma P z
  let H (A : BandMatrix W ℓ) := boxTotalSpectralMark R A z
  let a : Site W ℓ := (⟨0,hℓ⟩,⟨0,hW⟩)
  let T (A : BandMatrix W ℓ) : ℂ × BandMatrix W ℓ := (z,A)
  let B (p : ℂ × BandMatrix W ℓ) := boxTotalSpectralMark R p.2 p.1
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hB : Measurable B := measurable_boxTotalSpectralMark (W:=W) R
  have hH : Measurable H := by
    change Measurable (B ∘ T)
    exact hB.comp hT
  have hc : (fun A ↦ (H A)⁻¹*H A)=ᵐ[S] (fun _ ↦ 1) := by
    filter_upwards [hReg] with A hA
    exact ENNReal.inv_mul_cancel (boxTotalSpectralMark_ne_zero_of_regular R hW hR A z a hA)
      (boxTotalSpectralMark_ne_top R A z)
  change S=d z • (boxSpectralMatrixKernel R z).withDensity H
  have hMu := boxUnmarkedSpectralSlice_eq_smul_kernel R z hz (h₀ z) (h₁ z)
  rw [← withDensity_smul_measure (d z) H,← hMu]
  change S=(S.withDensity (H⁻¹)).withDensity H
  rw [← withDensity_mul _ hH.inv hH]
  have he : H⁻¹*H=ᵐ[S] (1 : BandMatrix W ℓ → ℝ≥0∞) := hc
  rw [withDensity_congr_ae he,withDensity_one]

theorem ae_ringSigma_eq_weighted_kernel (hW : 0<W) (hℓ : 4≤ℓ) :
    ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) z=
        finiteRingDensity W ℓ z • (boxSpectralMatrixKernel Adjacent z).withDensity
          (fun A ↦ boxTotalSpectralMark Adjacent A z) :=
  ae_boxSigma_eq_weighted_kernel Adjacent hW (by omega) (fun _ ↦ Or.inl rfl)
    (matrixLaw W ℓ) (ae_charpoly_separable hW) (ae_charpoly_coprime_principalMinors hW hℓ)
    (matrixLaw_eq_map_splitBoxRow W ℓ) (ae_ringSpectralSlice_univ hW hℓ)
    (fun z ↦ by
      unfold finiteRingDensity
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        (gaussianSpectrumDensity_pos _ hW (by omega) (traceShiftVariance_pos hW (by omega)) z).ne')
    (finiteRingDensity_ne_top hW (by omega))

theorem ae_openSigma_eq_weighted_kernel (hW : 0<W) (hℓ : 0<ℓ) :
    ∀ᵐ z : ℂ ∂volume,
      boxSigma (fun p : Site W ℓ × Site W ℓ ↦ OpenAdjacent p.1.1 p.2.1) z=
        finiteOpenDensity W ℓ z • (boxSpectralMatrixKernel OpenAdjacent z).withDensity
          (fun A ↦ boxTotalSpectralMark OpenAdjacent A z) :=
  ae_boxSigma_eq_weighted_kernel OpenAdjacent hW hℓ (fun _ ↦ Or.inl rfl)
    (openMatrixLaw W ℓ) (ae_openCharpoly_separable hW) (ae_openCharpoly_coprime_principalMinors hW)
    (openMatrixLaw_eq_map_splitBoxRow W ℓ) (ae_openSpectralSlice_univ hW hℓ)
    (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne') (finiteOpenDensity_ne_top hW hℓ)

end NHBandPoisson
