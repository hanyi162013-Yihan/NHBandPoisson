module

public import NHBandPoisson.OpenJointMassAngleLaw
public import NHBandPoisson.OpenRegularSpectralMoment
public import NHBandPoisson.SpectralRowDensitySymmetry

/-! The marked spectral intensity and its reference Gaussian density on
the two eigenlines. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

noncomputable def openMarkedReferenceWeight (W n : ℕ)
    (p : ℂ × JointLinePair (OpenJointScalarCount (W+2) (n+1))) : ℝ≥0∞ :=
  let hW : 0<W+2 := by omega
  let hℓ := Nat.succ_pos n
  let S := openJointScalarSupport hW hℓ
  let hS := openJointScalarSupport_pivots hW hℓ
  let l := normalizedGaussianDirection p.2.1
  let r := normalizedGaussianDirection p.2.2
  jointSpectralFibreWeight (W+2) S hS p.1 l r*jointProjectiveLineMark (W+2) S l r

theorem measurable_openMarkedReferenceWeight (W n : ℕ) : Measurable (openMarkedReferenceWeight W n) := by
  let hW : 0<W+2 := by omega
  let hℓ := Nat.succ_pos n
  let S := openJointScalarSupport hW hℓ
  let hS := openJointScalarSupport_pivots hW hℓ
  let k := OpenJointScalarCount (W+2) (n+1)
  let Z (p : ℂ × JointLinePair k) : ℂ × JointLinePair k :=
    (p.1,normalizedGaussianDirection p.2.1,normalizedGaussianDirection p.2.2)
  have hZ : Measurable Z := measurable_fst.prodMk
    ((measurable_normalizedGaussianDirection.comp measurable_snd.fst).prodMk
      (measurable_normalizedGaussianDirection.comp measurable_snd.snd))
  have hJ := (measurable_jointSpectralFibreWeight (W+2) S hS).comp hZ
  have hM := (measurable_jointProjectiveLineMark (W+2) S).comp (measurable_snd.comp hZ)
  exact hJ.mul hM

noncomputable def openMarkedReferenceLaw (W n : ℕ) (z : ℂ) :
    Measure (JointLinePair (OpenJointScalarCount (W+2) (n+1))) :=
  let μ := jointReferenceGaussian (OpenJointScalarCount (W+2) (n+1))
  (μ.prod μ).withDensity (fun p ↦ openMarkedReferenceWeight W n (z,p))

theorem lintegral_openMarkedReferenceLaw (W n : ℕ) (z : ℂ)
    {F : JointLinePair (OpenJointScalarCount (W+2) (n+1)) → ℝ≥0∞} (hF : Measurable F) :
    let μ := jointReferenceGaussian (OpenJointScalarCount (W+2) (n+1))
    (∫⁻ p,F p ∂openMarkedReferenceLaw W n z)=
      ∫⁻ p,openMarkedReferenceWeight W n (z,p)*F p ∂μ.prod μ :=
  lintegral_withDensity_eq_lintegral_mul _ ((measurable_openMarkedReferenceWeight W n).comp
    (measurable_const.prodMk measurable_id)) hF

set_option maxHeartbeats 2200000 in
/-- The marked reference law represents the actual two-line intensity
against measurable tests invariant under both line phases. -/
theorem lintegral_openMarkedReferenceLaw_lineTest (W n : ℕ)
    (F : ℂ × JointLinePair (OpenJointScalarCount (W+2) (n+1)) → ℝ≥0∞) (hF : Measurable F)
    (hPhase : ∀ z l r (a b : ℂ), ‖a‖=1 → ‖b‖=1 → F (z,a • l,b • r)=F (z,l,r)) :
    let hW : 0<W+2 := by omega
    let hℓ := Nat.succ_pos n
    let k := OpenJointScalarCount (W+2) (n+1)
    let S := openJointScalarSupport hW hℓ
    let hS := openJointScalarSupport_pivots hW hℓ
    let H (p : ℂ × JointLinePair k) := jointProjectiveLineMark (W+2) S p.2.1 p.2.2*F p
    (gaussianProjectiveChartConstant k)^2*
      (∑ j : JointSpectralLabel k,∫⁻ x,jointChartUnitLineTest S hS H
        (jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x)) ∂openSampleLaw (W+2) (n+1))=
      jointGaussianFibreConstant (W+2) S*(∫⁻ z,∫⁻ p,
        F (z,normalizedGaussianDirection p.1,normalizedGaussianDirection p.2)
          ∂openMarkedReferenceLaw W n z) := by
  intro hW hℓ k S hS H
  let μ := (jointReferenceGaussian k).prod (jointReferenceGaussian k)
  let L (p : JointLinePair k) := normalizedGaussianDirection p.1
  let R (p : JointLinePair k) := normalizedGaussianDirection p.2
  have hH : Measurable H := ((measurable_jointProjectiveLineMark (W+2) S).comp measurable_snd).mul hF
  have hHP (z : ℂ) (l r : Fin (k+1) → ℂ) (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
      H (z,a • l,b • r)=H (z,l,r) := by
    unfold H
    rw [jointProjectiveLineMark_smul _ _ (norm_ne_zero_iff.mp (ha ▸ one_ne_zero))
      (norm_ne_zero_iff.mp (hb ▸ one_ne_zero)),hPhase z l r a b ha hb]
  have h := lintegral_openJointGaussian_referenceLineTest hW hℓ H hH hHP
  have hEq (z : ℂ) :
      (∫⁻ p,F (z,L p,R p) ∂openMarkedReferenceLaw W n z)=
        ∫⁻ p,jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*H (z,L p,R p) ∂μ := by
    have hL : Measurable L := measurable_normalizedGaussianDirection.comp measurable_fst
    have hR : Measurable R := measurable_normalizedGaussianDirection.comp measurable_snd
    have hG : Measurable (fun p : JointLinePair k ↦ F (z,L p,R p)) :=
      hF.comp (measurable_const.prodMk (hL.prodMk hR))
    rw [lintegral_openMarkedReferenceLaw W n z hG]
    apply lintegral_congr
    intro p
    change (jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*
      jointProjectiveLineMark (W+2) S (L p) (R p))*F (z,L p,R p)=_
    exact mul_assoc ..
  change _=jointGaussianFibreConstant (W+2) S*
    (∫⁻ z,∫⁻ p,F (z,L p,R p) ∂openMarkedReferenceLaw W n z)
  simp_rw [hEq]
  exact h

set_option maxHeartbeats 2300000 in
private theorem lintegral_openMarkedReferenceLaw_eigenvalueSum (W n : ℕ)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    let hW : 0<W+2 := by omega
    let k := OpenJointScalarCount (W+2) (n+1)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    (gaussianProjectiveChartConstant k)^2*
      (∫⁻ A,∑ j,boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*
        F (orderedEigenvalues A j) ∂openMatrixLaw (W+2) (n+1))=
      jointGaussianFibreConstant (W+2) S*
        ∫⁻ z,openMarkedReferenceLaw W n z Set.univ*F z := by
  intro hW k S
  let hℓ := Nat.succ_pos n
  let hS := openJointScalarSupport_pivots hW hℓ
  let μ := (jointReferenceGaussian k).prod (jointReferenceGaussian k)
  let H (p : ℂ × JointLinePair k) := jointProjectiveLineMark (W+2) S p.2.1 p.2.2*F p.1
  let E (p : ℂ × BandMatrix (W+2) (n+1)) := boxTotalSpectralMark OpenAdjacent p.2 p.1*F p.1
  have hH : Measurable H := ((measurable_jointProjectiveLineMark (W+2) S).comp measurable_snd).mul
    (hF.comp measurable_fst)
  have hE : Measurable E := (measurable_boxTotalSpectralMark OpenAdjacent).mul (hF.comp measurable_fst)
  have hPhase (z : ℂ) (l r : Fin (k+1) → ℂ) (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
      H (z,a • l,b • r)=H (z,l,r) := by
    unfold H
    rw [jointProjectiveLineMark_smul _ _ (norm_ne_zero_iff.mp (ha ▸ one_ne_zero))
      (norm_ne_zero_iff.mp (hb ▸ one_ne_zero))]
  have h := lintegral_openJointGaussian_referenceLineTest hW hℓ H hH hPhase
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW hℓ
  let d := finCongr (Fintype.card_congr e)
  have hm (j : JointSpectralLabel k) :
      Measurable (fun A : BandMatrix (W+2) (n+1) ↦ E (orderedEigenvalues A (d j),A)) :=
    hE.comp (((measurable_pi_apply (d j)).comp measurable_orderedEigenvalues).prodMk measurable_id)
  have hEq (j : JointSpectralLabel k) :
      (∫⁻ x,jointChartUnitLineTest S hS H
        (jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x)) ∂openSampleLaw (W+2) (n+1))=
      ∫⁻ A,E (orderedEigenvalues A (d j),A) ∂openMatrixLaw (W+2) (n+1) := by
    rw [show openMatrixLaw (W+2) (n+1)=(openSampleLaw (W+2) (n+1)).map assembleOpen from rfl,
      lintegral_map (hm j) (continuous_assembleOpen _ _).measurable]
    apply lintegral_congr_ae
    have hAE : ∀ᵐ x ∂openSampleLaw (W+2) (n+1),
        JointLabeledCofactorsNonzero S j (openJointScalarEntries hW hℓ x) := by
      have hMap := measurePreserving_openJointScalarEntries hW hℓ
      have hv := ae_openJointLabeledCofactorsNonzero hW hℓ j
      rw [← hMap.map_eq] at hv
      exact ae_of_ae_map hMap.measurable.aemeasurable hv
    filter_upwards [hAE] with x hx
    let E₀ := openJointScalarEntries hW hℓ x
    let Y := jointLabeledShift S j E₀
    let i := Fin.last k
    let l := jointPinnedAdjugateLine Yᵀ i
    let r := jointPinnedAdjugateLine Y i
    let z := jointLabeledEigenvalue S j E₀
    let A := assembleOpen x
    have hl : l i=1 := by
      apply jointPinnedAdjugateLine_at_pin
      simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hx i
    have hr : r i=1 := jointPinnedAdjugateLine_at_pin _ _ (hx i)
    have he : z=orderedEigenvalues A (d j) := jointLabeledEigenvalue_openJointScalar hW hℓ x j
    rw [← he]
    unfold jointChartUnitLineTest jointSquareBranchInverse
    rw [jointChartParametersOfEntry_entries]
    change H (z,normalizedGaussianDirection (jointChartLine (l ∘ Fin.castSucc)),
      normalizedGaussianDirection (jointChartLine (r ∘ Fin.castSucc)))=E (z,A)
    rw [jointChartLine_restrict_eq l hl,jointChartLine_restrict_eq r hr]
    unfold H E
    rw [← boxTotalSpectralMark_eq_openJointProjectiveLineMark hW hℓ x j hx]
  have hInt (z : ℂ) :
      (∫⁻ p,openMarkedReferenceWeight W n (z,p)*F z ∂μ)=openMarkedReferenceLaw W n z Set.univ*F z := by
    have hz : Measurable (fun p : JointLinePair k ↦ openMarkedReferenceWeight W n (z,p)) :=
      (measurable_openMarkedReferenceWeight W n).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hz,openMarkedReferenceLaw,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  let L (p : JointLinePair k) := normalizedGaussianDirection p.1
  let R (p : JointLinePair k) := normalizedGaussianDirection p.2
  change (gaussianProjectiveChartConstant k)^2*(∑ j : JointSpectralLabel k,∫⁻ x,
    jointChartUnitLineTest S hS H (jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x))
      ∂openSampleLaw (W+2) (n+1))=jointGaussianFibreConstant (W+2) S*
        (∫⁻ z,∫⁻ p,jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*H (z,L p,R p) ∂μ) at h
  have hProd (z : ℂ) (p : JointLinePair k) :
      jointSpectralFibreWeight (W+2) S hS z (L p) (R p)*H (z,L p,R p)=
        openMarkedReferenceWeight W n (z,p)*F z := (mul_assoc ..).symm
  simp_rw [hEq,hProd] at h
  rw [← lintegral_finsetSum _ (fun j _ ↦ hm j)] at h
  have hSum (A : BandMatrix (W+2) (n+1)) :
      (∑ j,E (orderedEigenvalues A (d j),A))=
        ∑ j,boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*F (orderedEigenvalues A j) :=
    d.sum_comp (fun j ↦ E (orderedEigenvalues A j,A))
  simp_rw [hInt] at h
  refine Eq.trans ?_ h
  congr 1
  exact lintegral_congr (fun A ↦ (hSum A).symm)

theorem measurable_openMarkedReferenceLaw_univ (W n : ℕ) :
    Measurable (fun z ↦ openMarkedReferenceLaw W n z Set.univ) := by
  change Measurable (fun z ↦ ((jointReferenceGaussian (OpenJointScalarCount (W+2) (n+1))).prod
    (jointReferenceGaussian (OpenJointScalarCount (W+2) (n+1)))).withDensity
      (fun p ↦ openMarkedReferenceWeight W n (z,p)) Set.univ)
  simp only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (measurable_openMarkedReferenceWeight W n).lintegral_prod_right'

noncomputable def openMarkedReferenceScale (W n : ℕ) : ℝ≥0∞ :=
  let hW : 0<W+2 := by omega
  let S := openJointScalarSupport hW (Nat.succ_pos n)
  let k := OpenJointScalarCount (W+2) (n+1)
  (((W+2)*(n+1):ℕ):ℝ≥0∞)⁻¹*
    (jointGaussianFibreConstant (W+2) S*((gaussianProjectiveChartConstant k)^2)⁻¹)

private theorem openMarkedReferenceScale_ne_zero (W n : ℕ) : openMarkedReferenceScale W n≠0 := by
  unfold openMarkedReferenceScale jointGaussianFibreConstant
  have h₀ (a : ℝ) (ha : 0<a) (d : ℕ) : ENNReal.ofReal (a^d)≠0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (mul_ne_zero (mul_ne_zero (h₀ _ (by positivity) _) (h₀ _ (by positivity) _))
      (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (gaussianProjectiveChartConstant_ne_top _))))

set_option maxHeartbeats 1900000 in
theorem ae_openMarkedReferenceLaw_scaled_total (W n : ℕ) :
    (fun z ↦ openMarkedReferenceScale W n*openMarkedReferenceLaw W n z Set.univ)
      =ᵐ[(volume : Measure ℂ)] boxMarkedDensity
        (fun p : Site (W+2) (n+1) × Site (W+2) (n+1) ↦ OpenAdjacent p.1.1 p.2.1) (fun _ ↦ 1) := by
  let w := W+2
  let ℓ := n+1
  let hW : 0<w := by omega
  let hℓ := Nat.succ_pos n
  let k := OpenJointScalarCount w ℓ
  let d := (gaussianProjectiveChartConstant k)^2
  let C := jointGaussianFibreConstant w (openJointScalarSupport hW hℓ)
  let N := (((w*ℓ:ℕ):ℝ≥0∞)⁻¹)
  let c := openMarkedReferenceScale W n
  let P : BoxEntrySupport w ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let f (z : ℂ) := openMarkedReferenceLaw W n z Set.univ
  let g := boxMarkedDensity P (fun _ ↦ 1)
  have hf : Measurable f := measurable_openMarkedReferenceLaw_univ W n
  have hg : Measurable g := measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ ↦
    measurable_boxRowMarkedDensity P i measurable_const))
  refine ae_eq_of_lintegral_mul_spectralTest_eq (hf.const_mul c) hg ?_
  intro F hF
  let H (p : ℂ × BandMatrix w ℓ) := F p.1
  let A (B : BandMatrix w ℓ) :=
    ∑ j,boxTotalSpectralMark OpenAdjacent B (orderedEigenvalues B j)*F (orderedEigenvalues B j)
  have hH : Measurable H := hF.comp measurable_fst
  have hA : Measurable A := by
    apply Finset.measurable_fun_sum
    intro j _
    have hz : Measurable (fun B : BandMatrix w ℓ ↦ orderedEigenvalues B j) := measurable_orderedEigenvalues.eval
    exact ((measurable_boxTotalSpectralMark OpenAdjacent).comp (hz.prodMk measurable_id)).mul (hF.comp hz)
  have hAeq (B : BandMatrix w ℓ) : boxMarkedSpectralSum P H B=N*A B :=
    boxMarkedSpectralSum_eq_totalMark OpenAdjacent H B
  have hG (z : ℂ) : boxMarkedDensity P H z=g z*F z := by
    unfold boxMarkedDensity H g
    have hRow (i : Site w ℓ) := boxRowMarkedDensity_mul_spectralTest P i
      (measurable_const (a:=(1:ℝ≥0∞))) F hF z (openMatrixLaw w ℓ)
      (openMatrixLaw_eq_map_splitBoxRow w ℓ i)
    simp only [one_mul] at hRow
    change N*(∑ i,boxRowMarkedDensity P i (fun p ↦ F p.1) z)=
      (N*∑ i,boxRowMarkedDensity P i (fun _ ↦ 1) z)*F z
    simp_rw [hRow]
    rw [← Finset.sum_mul,mul_assoc N]
  have h₁ := lintegral_openMarkedSpectralSum hW hH
  change (∫⁻ B,boxMarkedSpectralSum P H B ∂openMatrixLaw w ℓ)=∫⁻ z,boxMarkedDensity P H z at h₁
  simp_rw [hAeq,hG] at h₁
  rw [lintegral_const_mul _ hA] at h₁
  have h₂ := lintegral_openMarkedReferenceLaw_eigenvalueSum W n hF
  change d*(∫⁻ B,A B ∂openMatrixLaw w ℓ)=C*(∫⁻ z,f z*F z) at h₂
  have hd : d≠0 := pow_ne_zero _ (gaussianProjectiveChartConstant_ne_zero _)
  have hd' : d≠⊤ := ENNReal.pow_ne_top (gaussianProjectiveChartConstant_ne_top _)
  change (∫⁻ z,(c*f z)*F z)=∫⁻ z,g z*F z
  simp_rw [mul_assoc c]
  have hfF : Measurable (fun z ↦ f z*F z) := hf.mul hF
  rw [lintegral_const_mul _ hfF,← h₁]
  change (N*(C*d⁻¹))*(∫⁻ z,f z*F z)=N*(∫⁻ B,A B ∂openMatrixLaw w ℓ)
  have h₃ := congrArg (fun x : ℝ≥0∞ ↦ (N*d⁻¹)*x) h₂
  have hc (x : ℝ≥0∞) : (N*(C*d⁻¹))*x=(N*d⁻¹)*(C*x) := by ac_rfl
  rw [hc,← h₃,mul_assoc N,← mul_assoc d⁻¹,ENNReal.inv_mul_cancel hd hd',one_mul]

theorem ae_openMarkedReferenceLaw_univ_ne_top (W n : ℕ) :
    ∀ᵐ z : ℂ ∂volume,openMarkedReferenceLaw W n z Set.univ≠⊤ := by
  filter_upwards [ae_openMarkedReferenceLaw_scaled_total W n] with z hz h
  rw [h,ENNReal.mul_top (openMarkedReferenceScale_ne_zero W n)] at hz
  have hBound := boxMarkedDensity_one_le
    (fun p : Site (W+2) (n+1) × Site (W+2) (n+1) ↦ OpenAdjacent p.1.1 p.2.1)
    (by omega) (Nat.succ_pos n) z
  exact ENNReal.ofReal_ne_top (top_le_iff.mp (hz.symm ▸ hBound))

end NHBandPoisson
