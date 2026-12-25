module

public import NHBandPoisson.GinibreEigenlineMicroscopicHermitianMoment
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! The wide-band quadratic-form error holds simultaneously for the
original left and right eigenlines in a fixed microscopic disk. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem ginibre_window_markov {W L : ℕ} (B : Set ℂ) (hB : MeasurableSet B)
    (g : BandMatrix W L→ℝ) (hg : Measurable g) {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (p : ℕ) (b : ℝ≥0∞)
    (hR : (∫⁻ x : EigenpairMark W L,B.indicator (fun _ ↦ ENNReal.ofReal (g x.2^p)) x.1
      ∂rightEigenpairCountingMeasure W L)≤b*ENNReal.ofReal (s^p))
    (hL : (∫⁻ x : EigenpairMark W L,B.indicator (fun _ ↦ ENNReal.ofReal (g x.2^p)) x.1
      ∂leftEigenpairCountingMeasure W L)≤b*ENNReal.ofReal (s^p)) :
    matrixLaw W L (eigenlineWindowFailures B {P | g P≤t*s})≤
      2*b*(ENNReal.ofReal (t^p))⁻¹ := by
  let S := {P | g P≤t*s}
  let E := B×ˢSᶜ
  let e := ENNReal.ofReal (s^p)
  let r := ENNReal.ofReal (t^p)
  let f (x : EigenpairMark W L) := B.indicator (fun _ ↦ ENNReal.ofReal (g x.2^p)) x.1
  have hS : MeasurableSet S := measurableSet_le hg measurable_const
  have hE : MeasurableSet E := hB.prod hS.compl
  have he : e≠0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs p)
  have hr : r≠0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht p)
  have hOn (x : EigenpairMark W L) : E.indicator (fun _ ↦ r*e) x≤f x := by
    by_cases hx : x∈E
    · have hxB : x.1∈B := hx.1
      have hxS : t*s<g x.2 := lt_of_not_ge hx.2
      rw [indicator_of_mem hx]
      change _≤B.indicator (fun _ ↦ ENNReal.ofReal (g x.2^p)) x.1
      rw [indicator_of_mem hxB,← ENNReal.ofReal_mul (pow_nonneg ht.le _),← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg ht.le hs.le) hxS.le _)
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hTest (μ : Measure (EigenpairMark W L)) (hμ : (∫⁻ x,f x ∂μ)≤b*e) : μ E≤b*r⁻¹ := by
    have h := (lintegral_mono (μ:=μ) hOn).trans hμ
    rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ] at h
    have hh := mul_le_mul' (a:=(r*e)⁻¹) le_rfl h
    rw [← mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero hr he)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),one_mul] at hh
    refine hh.trans_eq ?_
    rw [ENNReal.mul_inv,show r⁻¹*e⁻¹*(b*e)=b*r⁻¹*(e*e⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel he ENNReal.ofReal_ne_top,mul_one]
    · exact Or.inl hr
    · exact Or.inl ENNReal.ofReal_ne_top
  let μ := matrixLaw W L
  have h₁ := (measure_exists_indexedEigenpair_le_count μ _ measurable_indexedRightEigenpair hE).trans (hTest _ hR)
  have h₂ := (measure_exists_indexedEigenpair_le_count μ _ measurable_indexedLeftEigenpair hE).trans (hTest _ hL)
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  change b*r⁻¹+b*r⁻¹=2*b*r⁻¹
  rw [← two_mul,← mul_assoc]

set_option maxHeartbeats 3900000 in
theorem exists_measure_ginibreMicroscopicDiskHermitianFailures_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (r : ℕ) :
    let p := 2*(r+1)
    ∃ (W₀ : ℕ) (η : ℝ) (C : ℝ≥0∞),0<η ∧ C≠⊤ ∧
      ∀ {l n : ℕ},3≤l+1 → W₀≤1+n → (l+1:ℝ)/(1+n:ℕ)≤η →
      ∀ {a : ℂ},a∈bulk δ → ∀ {R : ℝ},0≤R →
      ∀ (A : BandMatrix (1+n) (l+1)),A.IsHermitian → ‖A‖≤1 →
      let W := 1+n
      let N := W*(l+1)
      R/Real.sqrt (N:ℝ)≤δ/8 →
      ∀ {t : ℝ},0<t →
      let B := closedBall a (R/Real.sqrt (N:ℝ))
      let s := Real.sqrt ((l+1:ℝ)/W)
      let S := {P : BandMatrix W (l+1) | |ginibreEigenlineHermitianForm A P-A.trace.re/(N:ℝ)|≤t*s}
      matrixLaw W (l+1) (eigenlineWindowFailures B S)≤
        2*(ENNReal.ofReal (Real.pi*R^2)*C)*(ENNReal.ofReal (t^p))⁻¹ := by
  intro p
  obtain ⟨W₀,η,C,hη,hC,H⟩ := exists_lintegral_ginibreMicroscopicDiskEigenlineHermitianMoment_le hδ hδ' r
  refine ⟨W₀,η,C,hη,hC,?_⟩
  intro l n hL hW hRatio a ha R hR A hA hContract W N hSize t ht B s S
  let g (P : BandMatrix W (l+1)) := |ginibreEigenlineHermitianForm A P-A.trace.re/(N:ℝ)|
  have hg : Measurable g :=
    continuous_abs.measurable.comp ((continuous_ginibreEigenlineHermitianForm A).measurable.sub_const _)
  have hs : 0<s := Real.sqrt_pos.mpr (div_pos (by positivity) (by unfold W; positivity))
  obtain ⟨hR',hL'⟩ := H hL hW hRatio ha hR A hA hContract hSize
  have hAssoc : ENNReal.ofReal (Real.pi*R^2)*(C*ENNReal.ofReal (s^p))=
      (ENNReal.ofReal (Real.pi*R^2)*C)*ENNReal.ofReal (s^p) := (mul_assoc _ _ _).symm
  exact ginibre_window_markov B isClosed_closedBall.measurableSet g hg ht hs p _
    (hR'.trans_eq hAssoc) (hL'.trans_eq hAssoc)

end NHBandPoisson
