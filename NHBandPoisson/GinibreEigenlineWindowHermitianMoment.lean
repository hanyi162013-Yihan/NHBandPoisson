module

public import NHBandPoisson.GinibreLeftPalmHermitian
public import NHBandPoisson.GinibreEigenlineMicroscopicMassMoment

/-! Integrating the Palm quadratic-form estimate gives the marked
moment bound for the original right and left eigenlines in bulk windows. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 7800000 in
theorem exists_lintegral_ginibreBulkWindowEigenlineHermitianMoment_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    let p := 2*(r+1)
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ (B : Set ℂ),MeasurableSet B → B⊆bulk δ →
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let W := 1+n
      let N := W*(l+1)
      let f (x : EigenpairMark W (l+1)) :=
        B.indicator (fun _ ↦ ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/(N:ℝ)|^p)) x.1
      let D := (volume B*ENNReal.ofReal (N:ℝ))*(C*ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^p))
      (∫⁻ x,f x ∂rightEigenpairCountingMeasure W (l+1))≤D ∧
      (∫⁻ x,f x ∂leftEigenpairCountingMeasure W (l+1))≤D := by
  intro p
  obtain ⟨W₁,η₁,C,hη₁,hC,H⟩ := exists_ginibreRightPalmHermitian_evenMoment_le hδ hδ' r
  obtain ⟨η₂,W₂,hη₂,HD⟩ := exists_ringGinibreOnePoint_bounds hδ hδ'
  let b := ENNReal.ofReal (3*Real.pi⁻¹/2)
  refine ⟨max W₁ W₂,min η₁ η₂,b*C,lt_min hη₁ hη₂,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro l n hL hWidth hRatio B hB hBulk A hA hContract W N F D
  let G (x : EigenpairMark W (l+1)) := ENNReal.ofReal (|ginibreEigenlineHermitianForm A x.2-A.trace.re/(N:ℝ)|^p)
  let E := ENNReal.ofReal ((Real.sqrt ((l+1:ℝ)/W))^p)
  have hG : Measurable G := ((continuous_abs.measurable.comp
    (((continuous_ginibreEigenlineHermitianForm A).measurable.comp measurable_snd).sub_const _)).pow_const _).ennreal_ofReal
  have hW : 0<W := by unfold W; omega
  have hN : 0<N := Nat.mul_pos hW l.succ_pos
  have hR₂ : ((l+1:ℕ):ℝ)/W≤η₂ := by
    simpa only [W,Nat.cast_add,Nat.cast_one] using (hRatio.trans (min_le_right _ _))
  have hBound (z : ℂ) (hz : z∈bulk δ) := HD hL ((le_max_right _ _).trans hWidth) hW hR₂ z hz
  have hPos (z : ℂ) (hz : z∈bulk δ) : 0<crossoverRankOneSpectralDensity l n z := by
    rw [crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
    exact mul_pos (Nat.cast_pos.mpr hN) ((show 0<Real.pi⁻¹/2 by positivity).trans_le (hBound z hz).1)
  have hUp (z : ℂ) (hz : z∈bulk δ) :
      ENNReal.ofReal (crossoverRankOneSpectralDensity l n z)≤ENNReal.ofReal (N:ℝ)*b := by
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N),crossoverRankOneSpectralDensity_eq_ringGinibreOnePoint]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBound z hz).2 (Nat.cast_nonneg N))
  have hRight (S : Set ℂ) (hS : MeasurableSet S) (hSBulk : S⊆bulk δ) :
      (∫⁻ x,S.indicator (fun _ ↦ G x) x.1 ∂rightEigenpairCountingMeasure W (l+1))≤
        (volume S*ENNReal.ofReal (N:ℝ))*((b*C)*E) := by
    rw [lintegral_ginibreOriginalRightCount_on_eq_HaarPalm l n S hS (fun z hz ↦ hPos z (hSBulk hz)) G hG]
    refine (lintegral_mono_ae (g:=fun _ : ℂ ↦ ENNReal.ofReal (N:ℝ)*((b*C)*E)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem hS] with z hz
      have hPalm := H hL ((le_max_left _ _).trans hWidth) (hRatio.trans (min_le_left _ _)) z (hSBulk hz)
        A hA hContract
      have hN' : (N:ℝ)=((1+n:ℕ):ℝ)*(l+1) := by simp only [N,W,Nat.cast_mul,Nat.cast_succ]
      have hPalm' : (∫⁻ x,G x ∂ginibreRankOneFullHaarPalm (crossoverRankOneRingLayout l n)
          (schurFlagRingPivots (crossoverRankOneRingLayout l n) (by omega)) z)≤C*E := by
        unfold G
        rw [hN']
        exact hPalm
      exact (mul_le_mul' (hUp z (hSBulk hz)) hPalm').trans_eq (by ac_rfl)
    · rw [lintegral_const,Measure.restrict_apply_univ]
      ac_rfl
  refine ⟨hRight B hB hBulk,?_⟩
  let S := Complex.conjCLE ⁻¹' B
  have hS : MeasurableSet S := Complex.conjCLE.continuous.measurable hB
  have hSBulk : S⊆bulk δ := by
    intro z hz
    have h := hBulk hz
    change ‖Complex.conjCLE z‖^2≤1-δ at h
    change ‖z‖^2≤1-δ
    simpa only [Complex.conjCLE_apply,Complex.norm_conj] using h
  have hVol : volume S=volume B := by
    change volume (Complex.conjLIE ⁻¹' B)=volume B
    rw [← Measure.map_apply Complex.conjLIE.continuous.measurable hB,Complex.conjLIE.measurePreserving.map_eq]
  have hF : Measurable F := hG.indicator (measurable_fst hB)
  rw [leftEigenpairCountingMeasure_eq_map,lintegral_map hF measurable_conjugateSpectralMark]
  change (∫⁻ x,S.indicator (fun _ ↦ G x) x.1 ∂rightEigenpairCountingMeasure W (l+1))≤_
  exact (hRight S hS hSBulk).trans_eq (by rw [hVol])

end NHBandPoisson
