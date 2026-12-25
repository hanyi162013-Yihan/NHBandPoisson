module

public import NHBandPoisson.InverseOverlapRowDensity
public import NHBandPoisson.InverseOverlapMarkedRegression
public import NHBandPoisson.BulkDensityFromRadialTail

/-! Bulk positivity for each fixed width. Combine the one-row lower
bounds and the integrated factor-four overlap inequality. -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def ringInverseOverlapDensity (W ℓ : ℕ) (z : ℂ) : ℝ≥0∞ :=
  (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*∑ i : Site W ℓ, inverseOverlapRowDensity i z

set_option maxHeartbeats 1300000 in
theorem lintegral_ringInverseOverlapDensity_mul_test (hW : 0<W) (hℓ : 4≤ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ringInverseOverlapDensity W ℓ z*f z)=
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A, ∑ j : Fin (Fintype.card (Site W ℓ)),
        inverseOverlapMark (orderedEigenvalues A j,A)*f (orderedEigenvalues A j) ∂matrixLaw W ℓ) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let μ := matrixLaw W ℓ
  let H (i : Site W ℓ) (p : ℂ × BandMatrix W ℓ) :=
    ENNReal.ofReal (3*inverseOverlapRowShare Adjacent p.2 p.1 i)
  let J (i : Site W ℓ) (p : ℂ × BandMatrix W ℓ) := H i p*f p.1
  let d := (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hH (i : Site W ℓ) : Measurable (H i) :=
    ENNReal.measurable_ofReal.comp ((measurable_inverseOverlapRowShare Adjacent i).const_mul _)
  have hJ (i : Site W ℓ) : Measurable (J i) := (hH i).mul (hf.comp measurable_fst)
  have hDensity (i : Site W ℓ) : Measurable (boxRowMarkedDensity P i (J i)) :=
    measurable_boxRowMarkedDensity P i (hJ i)
  have hSum (i : Site W ℓ) : Measurable (boxRowMarkedSpectralSum P i (J i)) :=
    measurable_boxRowMarkedSpectralSum P i (hJ i)
  have hSplit (z : ℂ) : ringInverseOverlapDensity W ℓ z*f z=d*∑ i, boxRowMarkedDensity P i (J i) z := by
    unfold ringInverseOverlapDensity
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg (fun r : ℝ≥0∞ ↦ d*r)
    apply Finset.sum_congr rfl
    intro i _
    exact (boxRowMarkedDensity_mul_spectralTest P i (hH i) f hf z μ
      (matrixLaw_eq_map_splitBoxRow W ℓ i)).symm
  simp_rw [hSplit]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ ↦ hDensity i)),
    lintegral_finsetSum _ (fun i _ ↦ hDensity i)]
  have hRow (i : Site W ℓ) : (∫⁻ z, boxRowMarkedDensity P i (J i) z)=
      ∫⁻ A, boxRowMarkedSpectralSum P i (J i) A ∂μ :=
    (lintegral_ringRowMarkedSpectralSum hW i (hJ i)).symm
  simp_rw [hRow]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hSum i)]
  apply congrArg (fun r : ℝ≥0∞ ↦ d*r)
  apply lintegral_congr_ae
  filter_upwards [ae_charpoly_separable (ℓ:=ℓ) hW,ae_charpoly_coprime_principalMinors hW hℓ] with A hSep hC
  let Z (j : Fin (Fintype.card (Site W ℓ))) := orderedEigenvalues A j
  let E (i : Site W ℓ) : AdjacentRowColumns Adjacent i ↪ Site W ℓ :=
    Function.Embedding.subtype (fun x : Site W ℓ ↦ Adjacent i.1 x.1)
  change (∑ i, ∑ j, gaussianRowSpectralMark W A (Z j) i (E i)*(H i (Z j,A)*f (Z j)))=
    ∑ j, inverseOverlapMark (Z j,A)*f (Z j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hReg := mem_boxSpectralRegularSet_orderedEigenvalues A hSep hC j
  have hM (i : Site W ℓ) : (principalMinor (shiftedBandMatrix A (Z j)) i).det≠0 :=
    (eval_principalMinor_charpoly_ne_zero_iff A i (Z j)).mp (hReg.2.2 i)
  rw [show inverseOverlapMark (Z j,A)=ENNReal.ofReal (inverseOverlapByAdjugate (A-Z j • 1)) from rfl,
    ofReal_inverseOverlapByAdjugate_eq_rowShares Adjacent hW (fun _ ↦ Or.inl rfl) A (Z j) hReg.2.1 hM]

theorem lintegral_ringInverseOverlapDensity_le_finiteRingDensity (hW : 0<W) (hℓ : 4≤ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hSupp : ∀ z, 1<‖z‖ → f z=0) :
    (∫⁻ z, ringInverseOverlapDensity W ℓ z*f z)≤
      ENNReal.ofReal 4*(∫⁻ z, finiteRingDensity W ℓ z*f z) := by
  let i : Site W ℓ := (⟨0,by omega⟩,⟨0,hW⟩)
  rw [lintegral_ringInverseOverlapDensity_mul_test hW hℓ hf,
    lintegral_finiteRingDensity_mul_test_eq hW (by omega : 0<ℓ) f hf,
    ← lintegral_rightEigenpairCountingMeasure_fst hf, ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl (lintegral_inverseOverlapMark_le hW hℓ i hf hSupp)).trans_eq ?_
  exact mul_left_comm _ _ _

theorem exists_finiteRingDensity_lower_fixedWidth (W : ℕ) (hW : 0<W)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c : ℝ, 0<c ∧ ∀ ℓ : ℕ, 4≤ℓ → ∀ z∈bulk δ, c≤(finiteRingDensity W ℓ z).toReal := by
  let β := δ/2
  have hβ : 0<β := by dsimp [β]; linarith
  have hβ' : β<1 := by dsimp [β]; linarith
  obtain ⟨a,ha,hLower⟩ := exists_inverseOverlapRowDensity_lower_fixedWidth hβ hβ' W hW
  refine ⟨a/4,by positivity,?_⟩
  intro ℓ hℓ z hz
  apply le_finiteRingDensity_toReal_of_marked_test_comparison hW (by omega : 0<ℓ) ha
    (by norm_num : (0:ℝ)<4) (δ := β) (g := ringInverseOverlapDensity W ℓ)
  · intro w hw
    have hCard : ((Fintype.card (Site W ℓ):ℕ):ℝ≥0∞)=((W*ℓ:ℕ):ℝ≥0∞) := by rw [card_site]
    have hN₀ : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW (by omega : 0<ℓ)).ne'
    have hN₁ : ((W*ℓ:ℕ):ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
    calc
      _ = (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*∑ _ : Site W ℓ, ENNReal.ofReal a := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,← mul_assoc,
          ENNReal.inv_mul_cancel hN₀ hN₁,one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hLower ℓ hℓ i w hw)
  · intro f hf hSupp
    apply lintegral_ringInverseOverlapDensity_le_finiteRingDensity hW hℓ hf
    intro w hw
    apply hSupp
    intro h
    change ‖w‖^2≤1-β at h
    nlinarith only [h,hw,hβ,sq_nonneg (‖w‖-1)]
  · change ‖z‖^2<1-β
    have h : ‖z‖^2≤1-δ := hz
    dsimp [β]
    linarith

theorem exists_bulkMeanDensityLimit_lower_fixedWidth (W : ℕ) (hW : 0<W)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c : ℝ, 0<c ∧ ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z := by
  obtain ⟨c,hc,hFinite⟩ := exists_finiteRingDensity_lower_fixedWidth W hW hδ hδ'
  refine ⟨c,hc,?_⟩
  intro z hz
  apply ge_of_tendsto ((isBulkMeanDensity_bulkMeanDensityLimit W hW δ hδ hδ').tendsto_at hz)
  filter_upwards [eventually_ge_atTop 4] with ℓ hℓ
  exact hFinite ℓ hℓ z hz

theorem exists_bulkMeanDensityLimit_lower_of_referenceRingRadialTail {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hTail : ReferenceRingRadialTail (δ/2)) :
    ∃ c : ℝ, 0<c ∧ ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z := by
  obtain ⟨a,ha,hLarge⟩ := eventually_bulkMeanDensityLimit_pos_of_referenceRingRadialTail hδ hδ' hTail
  obtain ⟨W₀,hW₀⟩ := eventually_atTop.mp hLarge
  have hSmall (N : ℕ) : ∃ b : ℝ, 0<b ∧ ∀ W, 1≤W → W<N → ∀ z∈bulk δ, b≤bulkMeanDensityLimit W z := by
    induction N with
    | zero => exact ⟨1,one_pos,fun W _ hW ↦ False.elim (Nat.not_lt_zero W hW)⟩
    | succ N ih =>
      obtain ⟨b,hb,hBound⟩ := ih
      by_cases hN : 0<N
      · obtain ⟨d,hd,hNBound⟩ := exists_bulkMeanDensityLimit_lower_fixedWidth N hN hδ hδ'
        refine ⟨min b d,lt_min hb hd,?_⟩
        intro W hW hWN z hz
        by_cases h : W<N
        · exact (min_le_left _ _).trans (hBound W hW h z hz)
        · have he : W=N := by omega
          subst W
          exact (min_le_right _ _).trans (hNBound z hz)
      · exact ⟨b,hb,fun W hW hWN ↦ False.elim (by omega)⟩
  obtain ⟨b,hb,hB⟩ := hSmall W₀
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro W hW z hz
  by_cases h : W₀≤W
  · exact (min_le_left _ _).trans (hW₀ W h z hz)
  · exact (min_le_right _ _).trans (hB W hW (lt_of_not_ge h) z hz)

end NHBandPoisson
