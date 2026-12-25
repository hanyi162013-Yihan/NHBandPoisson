module

public import NHBandPoisson.OpenRegularSpectralMoment
public import NHBandPoisson.OpenIrregularSecondMoment

/-! A width-uniform almost-everywhere bound on the regular part of
the second inverse-mark density of the ordinary path. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openRegularSecondMoment (W n : ℕ) (c : ℝ) : ℂ → ℝ≥0∞ :=
  boxMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1)
    (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*openRegularRightTest W n c p)

theorem measurable_openRegularSecondMoment (W n : ℕ) (c : ℝ) :
    Measurable (openRegularSecondMoment W n c) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_boxRowMarkedDensity _ i ((measurable_boxSpectralInversePowerMark OpenAdjacent 2).mul
      (measurable_openRegularRightTest W n c)))

set_option maxHeartbeats 2200000 in
theorem exists_openRegularSecondMoment_le {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ C : ℝ, 0≤C ∧ ∀ W n : ℕ, 4/c≤(W+2:ℝ) →
      ∀ δ : ℝ, 0≤δ → ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
        openRegularSecondMoment W n c z≤ENNReal.ofReal C := by
  obtain ⟨K,hK,hBound⟩ := exists_lintegral_openRegularSpectral_inverse_le_marked hc hc'
  let C := K.toReal/Real.pi
  refine ⟨C,by unfold C; positivity,?_⟩
  intro W n hWidth δ hδ
  let w := W+2
  let ℓ := n+1
  let hW : 0<w := by omega
  let hL : 0<ℓ := Nat.succ_pos _
  let s := bulk δ
  let f := openRegularSecondMoment W n c
  let P : BoxEntrySupport w ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let N := (((w*ℓ:ℕ):ℝ≥0∞)⁻¹)
  have hs : MeasurableSet s := measurableSet_le (measurable_norm.pow_const 2) measurable_const
  have hAll (T : Set ℂ) (hT : MeasurableSet T) :
      (∫⁻ z in T,s.indicator f z)≤∫⁻ z in T,s.indicator (fun _ ↦ ENNReal.ofReal C) z := by
    let F : ℂ → ℝ≥0∞ := (s∩T).indicator 1
    have hF : Measurable F := measurable_const.indicator (hs.inter hT)
    have hSupport (z : ℂ) (hz : 1<‖z‖) : F z=0 := by
      apply Set.indicator_of_notMem
      intro h
      have h' : ‖z‖^2≤1-δ := h.1
      nlinarith [norm_nonneg z]
    let H (p : ℂ × BandMatrix w ℓ) :=
      boxSpectralInversePowerMark OpenAdjacent 2 p*openRegularRightTest W n c p
    let J (p : ℂ × BandMatrix w ℓ) := openRegularRightTest W n c p*F p.1
    have hH : Measurable H := (measurable_boxSpectralInversePowerMark OpenAdjacent 2).mul
      (measurable_openRegularRightTest W n c)
    have hJ : Measurable J := (measurable_openRegularRightTest W n c).mul (hF.comp measurable_fst)
    have hP (z : ℂ) :
        boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z=f z*F z := by
      change boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z=
        boxMarkedDensity P H z*F z
      simp only [J,← mul_assoc]
      change boxMarkedDensity P (fun p ↦ H p*F p.1) z=_
      unfold boxMarkedDensity
      simp_rw [fun i ↦ boxRowMarkedDensity_mul_spectralTest P i hH F hF z (openMatrixLaw w ℓ)
        (openMatrixLaw_eq_map_splitBoxRow w ℓ i),← Finset.sum_mul,mul_assoc]
    have hLeft := lintegral_openMarkedInversePow_eq_joint hW hL 1 hJ
    change (∫⁻ z,boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z)=_ at hLeft
    simp only [pow_one] at hLeft
    rw [lintegral_congr hP] at hLeft
    have hMain := hBound n W hWidth F hF hSupport
    have hRight :
        N*(∫⁻ A,∑ j,boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*
          (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
          ∂openMatrixLaw w ℓ)≤∫⁻ z,boxMarkedDensity P (fun _ ↦ 1) z*F z := by
      let U (p : ℂ × BandMatrix w ℓ) := F p.1
      have hU : Measurable U := hF.comp measurable_fst
      have hM (A : BandMatrix w ℓ) :
          boxMarkedSpectralSum P U A=N*∑ j,boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*
            F (orderedEigenvalues A j) := boxMarkedSpectralSum_eq_totalMark OpenAdjacent U A
      have hMeas : Measurable (fun A : BandMatrix w ℓ ↦ ∑ j,
          boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*F (orderedEigenvalues A j)) := by
        apply Finset.measurable_fun_sum
        intro j _
        have hZ : Measurable (fun A : BandMatrix w ℓ ↦ orderedEigenvalues A j) :=
          measurable_orderedEigenvalues.eval
        exact ((measurable_boxTotalSpectralMark OpenAdjacent).comp (hZ.prodMk measurable_id)).mul (hF.comp hZ)
      have hI : (∫⁻ z, boxMarkedDensity P U z)=∫⁻ z,boxMarkedDensity P (fun _ ↦ 1) z*F z := by
        apply lintegral_congr
        intro z
        have hFibre (i : Site w ℓ) := boxRowMarkedDensity_mul_spectralTest P i
          (measurable_const (a:=(1:ℝ≥0∞))) F hF z (openMatrixLaw w ℓ)
          (openMatrixLaw_eq_map_splitBoxRow w ℓ i)
        simp only [one_mul] at hFibre
        unfold boxMarkedDensity U
        simp_rw [hFibre,← Finset.sum_mul,mul_assoc]
      calc
        _≤N*(∫⁻ A,∑ j,boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j)*
            F (orderedEigenvalues A j) ∂openMatrixLaw w ℓ) := by
          apply mul_le_mul_of_nonneg_left _ zero_le
          apply lintegral_mono
          intro A
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left zero_le (openRegularRightTest_le_one W n c (orderedEigenvalues A j,A))) zero_le
        _=∫⁻ A,boxMarkedSpectralSum P U A ∂openMatrixLaw w ℓ := by rw [lintegral_congr hM,lintegral_const_mul _ hMeas]
        _=_ := (lintegral_openMarkedSpectralSum hW hU).trans hI
    have hFibre : (∫⁻ z,f z*F z)≤∫⁻ z,ENNReal.ofReal C*F z := by
      rw [hLeft]
      change N*(∫⁻ A,∑ j,
        (boxTotalSpectralMark OpenAdjacent A (orderedEigenvalues A j))⁻¹*
          (openRegularRightTest W n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j))
        ∂openMatrixLaw w ℓ)≤_
      refine (mul_le_mul_of_nonneg_left hMain zero_le).trans ?_
      rw [mul_left_comm N K]
      refine (mul_le_mul_of_nonneg_left hRight zero_le).trans ?_
      have hMeas : Measurable (fun z ↦ boxMarkedDensity P (fun _ ↦ 1) z*F z) :=
        (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
          measurable_boxRowMarkedDensity P i measurable_const)).mul hF
      rw [← lintegral_const_mul K hMeas]
      apply lintegral_mono
      intro z
      have hC : K*ENNReal.ofReal (1/Real.pi)=ENNReal.ofReal C := by
        unfold C
        conv_lhs => rw [← ENNReal.ofReal_toReal hK,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1
        ring
      change K*(boxMarkedDensity P (fun _ ↦ 1) z*F z)≤ENNReal.ofReal C*F z
      rw [← hC,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (boxMarkedDensity_one_le P hW hL z) zero_le) zero_le
    have hId (v : ℂ → ℝ≥0∞) (z : ℂ) : T.indicator (s.indicator v) z=v z*F z := by
      by_cases h₁ : z∈s <;> by_cases h₂ : z∈T <;> simp [F,h₁,h₂]
    rw [← lintegral_indicator hT,← lintegral_indicator hT]
    simpa only [hId] using hFibre
  have hAE : s.indicator f≤ᵐ[(volume : Measure ℂ)]s.indicator (fun _ ↦ ENNReal.ofReal C) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((measurable_openRegularSecondMoment W n c).indicator hs)
      (fun T hT _ ↦ hAll T hT)
  filter_upwards [hAE] with z hz hzs
  have hz' : z∈s := hzs
  rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz'] at hz
  exact hz

end NHBandPoisson
