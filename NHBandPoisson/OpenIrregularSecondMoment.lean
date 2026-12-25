module

public import NHBandPoisson.OpenIrregularProfileDensity
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A pointwise almost-everywhere bound on the irregular part of the
ordinary open-path second inverse-mark density. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {k n : ℕ}

noncomputable def openIrregularSecondMoment (k n : ℕ) (c : ℝ) : ℂ → ℝ≥0∞ :=
  boxMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1)
    (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*openIrregularRightTest k n c p)

theorem measurable_openIrregularSecondMoment (k n : ℕ) (c : ℝ) :
    Measurable (openIrregularSecondMoment k n c) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
    measurable_boxRowMarkedDensity _ i
      ((measurable_boxSpectralInversePowerMark OpenAdjacent 2).mul (measurable_openIrregularRightTest k n c)))

set_option maxHeartbeats 1500000 in
theorem lintegral_finiteOpenDensity_mul_eq_rightProfile (k n : ℕ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, finiteOpenDensity (k+1) (n+1) z*F z)=
      (((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹)*pinnedChartMassConstantWidth k n)*
        ∫⁻ z, (∫⁻ y, openRightUnmarkedIncrementWeight k n z y)*F z := by
  have h := lintegral_open_pinnedRight_incrementProfile k n (hF.comp measurable_fst)
  simp only [Function.comp_apply] at h
  rw [lintegral_finiteOpenDensity_mul_test_eq (Nat.succ_pos _) (Nat.succ_pos _) F hF,
    lintegral_expectedSpectrum _ hF,h]
  rw [mul_assoc]
  apply congrArg (fun x : ℝ≥0∞ ↦ ((((k+1)*(n+1):ℕ):ℝ≥0∞)⁻¹)*
    (pinnedChartMassConstantWidth k n*x))
  apply lintegral_congr
  intro z
  have hU : Measurable (fun y ↦ openRightUnmarkedIncrementWeight k n z y) := by
    change Measurable (((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedIncrementWeight k n p.1 p.2)) ∘
      (fun y : Fin n → ℝ ↦ (z,y)))
    exact (measurable_openRightUnmarkedIncrementWeight k n).comp (measurable_const.prodMk measurable_id)
  exact lintegral_mul_const (F z) hU

set_option maxHeartbeats 2200000 in
theorem ae_openIrregularSecondMoment_le {δ c : ℝ} {T : ℝ≥0∞}
    (hTail : ∀ z∈bulk δ,
      (∫⁻ y in {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y},
        openRightUnmarkedIncrementWeight k n z y)≤T*(∫⁻ y, openRightUnmarkedIncrementWeight k n z y)) :
    ∀ᵐ z : ℂ ∂volume, z∈bulk δ →
      openIrregularSecondMoment k n c z≤
        ENNReal.ofReal (3*(k+1:ℕ)*(n+1:ℕ))*T*finiteOpenDensity (k+1) (n+1) z := by
  let w := k+1
  let ℓ := n+1
  let D := ENNReal.ofReal (3*(w:ℝ)*(ℓ:ℝ))
  let s := bulk δ
  let f := openIrregularSecondMoment k n c
  let g (z : ℂ) := D*T*finiteOpenDensity w ℓ z
  have hw : 0<w := Nat.succ_pos _
  have hℓ : 0<ℓ := Nat.succ_pos _
  have hs : MeasurableSet s := measurableSet_le (measurable_norm.pow_const 2) measurable_const
  have hSet : ∀ u : Set ℂ, MeasurableSet u →
      (∫⁻ z in u, s.indicator f z)≤∫⁻ z in u, s.indicator g z := by
    intro u hu
    let F : ℂ → ℝ≥0∞ := (s∩u).indicator 1
    have hF : Measurable F := measurable_const.indicator (hs.inter hu)
    let P : BoxEntrySupport w ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
    let H (p : ℂ × BandMatrix w ℓ) := boxSpectralInversePowerMark OpenAdjacent 2 p*
      openIrregularRightTest k n c p
    let J (p : ℂ × BandMatrix w ℓ) := openIrregularRightTest k n c p*F p.1
    let U (z : ℂ) (y : Fin n → ℝ) := openRightUnmarkedIncrementWeight k n z y
    let I (z : ℂ) := ∫⁻ y in {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y}, U z y
    let M (z : ℂ) := ∫⁻ y, U z y
    let K := ((((w*ℓ:ℕ):ℝ≥0∞)⁻¹)*pinnedChartMassConstantWidth k n)
    have hH : Measurable H := (measurable_boxSpectralInversePowerMark OpenAdjacent 2).mul
      (measurable_openIrregularRightTest k n c)
    have hJ : Measurable J := (measurable_openIrregularRightTest k n c).mul (hF.comp measurable_fst)
    have hMeasM : Measurable M := (measurable_openRightUnmarkedIncrementWeight k n).lintegral_prod_right'
    have hP (z : ℂ) : (boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z)=f z*F z := by
      change boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z=
        boxMarkedDensity P H z*F z
      simp only [J,← mul_assoc]
      change boxMarkedDensity P (fun p ↦ H p*F p.1) z=_
      unfold boxMarkedDensity
      simp_rw [fun i ↦ boxRowMarkedDensity_mul_spectralTest P i hH F hF z (openMatrixLaw w ℓ)
        (openMatrixLaw_eq_map_splitBoxRow w ℓ i), ← Finset.sum_mul,mul_assoc]
    have hBound : (∫⁻ z, f z*F z)≤D*(K*(∫⁻ z, I z*F z)) := by
      have h := lintegral_openMarkedSecondInv_le_dimension_mul_joint hw hℓ hJ
      change (∫⁻ z, boxMarkedDensity P (fun p ↦ boxSpectralInversePowerMark OpenAdjacent 2 p*J p) z)≤_ at h
      rw [lintegral_congr hP] at h
      change _≤D*(((((w*ℓ:ℕ):ℝ≥0∞)⁻¹))*
        (∫⁻ A, ∑ j, openIrregularRightTest k n c (orderedEigenvalues A j,A)*F (orderedEigenvalues A j)
          ∂openMatrixLaw w ℓ)) at h
      rw [lintegral_openRightIrregularSpectralSum k n c hF,← mul_assoc _ (pinnedChartMassConstantWidth k n)] at h
      exact h
    have hInt : (∫⁻ z, I z*F z)≤T*(∫⁻ z, M z*F z) := by
      have hMF : Measurable (fun z ↦ M z*F z) := hMeasM.mul hF
      rw [← lintegral_const_mul T hMF]
      apply lintegral_mono
      intro z
      by_cases hz : z∈s
      · exact (mul_le_mul_of_nonneg_right (hTail z hz) zero_le).trans_eq (mul_assoc _ _ _)
      · have hZ : F z=0 := Set.indicator_of_notMem (fun h ↦ hz h.1) _
        simp [hZ]
    have hMain : (∫⁻ z, f z*F z)≤∫⁻ z, g z*F z := calc
      _≤D*(K*(∫⁻ z,I z*F z)) := hBound
      _≤D*(K*(T*(∫⁻ z,M z*F z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInt zero_le) zero_le
      _=D*T*(∫⁻ z,finiteOpenDensity w ℓ z*F z) := by
        rw [lintegral_finiteOpenDensity_mul_eq_rightProfile k n hF]
        change D*(K*(T*_))=(D*T)*(K*_)
        ac_rfl
      _=_ := by
        have hMF : Measurable (fun z ↦ finiteOpenDensity w ℓ z*F z) :=
          ((measurable_gaussianSpectrumDensity _ _).const_mul _).mul hF
        change (D*T)*(∫⁻ z, finiteOpenDensity w ℓ z*F z)=_
        rw [← lintegral_const_mul (D*T) hMF]
        exact lintegral_congr (fun z ↦ (mul_assoc _ _ _).symm)
    have hId (v : ℂ → ℝ≥0∞) (z : ℂ) : u.indicator (s.indicator v) z=v z*F z := by
      by_cases hs' : z∈s <;> by_cases hu' : z∈u <;> simp [F,hs',hu']
    rw [← lintegral_indicator hu,← lintegral_indicator hu]
    simpa only [hId] using hMain
  have hAE : s.indicator f≤ᵐ[(volume : Measure ℂ)]s.indicator g :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((measurable_openIrregularSecondMoment k n c).indicator hs)
      (fun u hu _ ↦ hSet u hu)
  filter_upwards [hAE] with z hz
  intro h
  have hz' : z∈s := h
  rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz'] at hz
  exact hz

end NHBandPoisson
