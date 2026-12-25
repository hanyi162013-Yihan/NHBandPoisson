module

public import NHBandPoisson.PoissonDirectionRingTransfer

/-! An exponential tilt cancels the Gaussian row weight. The extra factor
in the counting estimate allows the marked adjugate in place of the
ordinary eigenpair Jacobian. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {m k : ℕ}

def countTest (W : ℕ) (r : Fin ℓ) (c : ℝ) (f : ℂ → ℝ≥0∞)
    (p : ℝ × ℂ × RingIncrements ℓ) : ℝ≥0∞ :=
  (bad ℓ (‖p.2.1‖^2) c).indicator
    (fun y ↦ ENNReal.ofReal (Real.exp ‖y.val‖) *
      (ENNReal.ofReal (Real.exp (p.1*W*tilt r (‖p.2.1‖^2) y)) * f p.2.1)) p.2.2

theorem measurable_countTest (W : ℕ) (r : Fin ℓ) (c : ℝ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) : Measurable (countTest W r c f) := by
  let X := ℝ × ℂ × RingIncrements ℓ
  let B : Set X := {p | p.2.2 ∈ bad ℓ (‖p.2.1‖^2) c}
  have hz : Measurable (fun p : X ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : X ↦ p.2.2) := measurable_snd.comp measurable_snd
  have ht (j) : Measurable (fun p : X ↦ tilt j (‖p.2.1‖^2) p.2.2) := by
    unfold tilt ratio neighborhoodRatio
    have hv (i : Fin ℓ) := (measurable_pi_apply i).comp (measurable_subtype_coe.comp hy)
    exact ((hz.norm.pow_const 2).const_mul _).div
      ((measurable_const.add (hv _).neg.exp).add (hv _).exp)
  have hB : MeasurableSet B := by
    change MeasurableSet {p : X | ∃ j,1-c < tilt j (‖p.2.1‖^2) p.2.2}
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (ht j)
  let G (p : X) := ENNReal.ofReal (Real.exp ‖p.2.2.val‖) *
    (ENNReal.ofReal (Real.exp (p.1*W*tilt r (‖p.2.1‖^2) p.2.2)) * f p.2.1)
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp
    (measurable_subtype_coe.comp hy).norm.exp).mul
    ((ENNReal.measurable_ofReal.comp (((measurable_fst.mul_const _).mul (ht r)).exp)).mul (hf.comp hz))
  have hEq : countTest W r c f = B.indicator G := by
    funext p
    unfold countTest
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      change p.2.2 ∈ bad ℓ (‖p.2.1‖^2) c at hp
      rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      change p.2.2 ∉ bad ℓ (‖p.2.1‖^2) c at hp
      rw [indicator_of_notMem hp]
  rw [hEq]
  exact hG.indicator hB

set_option maxHeartbeats 900000 in
theorem count_tail_all {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ A : ℝ, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ i : Site (m+2) (k+1),
      ∀ {f : ℂ → ℝ≥0∞}, Measurable f → (∀ z, z∉bulk δ → f z=0) →
        let μ := rightEigenpairCountingMeasure (m+2) (k+1)
        (∫⁻ p,countTest W i.1 c f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
          pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) ≤
          ((m+1:ℕ):ℝ≥0∞) * (ENNReal.ofReal ((W:ℝ)^(-A)) * ∫⁻ p,f p.1 ∂μ) := by
  obtain ⟨c,hc,he⟩ := profile_tail_all hδ hδ'
  refine ⟨c,hc,fun A ↦ ?_⟩
  filter_upwards [he A] with W h m k hw hk hn i f hf hSupp
  apply counting_beta_le hk i hf (measurable_countTest W i.1 c hf) ENNReal.ofReal_ne_top
  intro u hu z
  by_cases hz : z∈bulk δ
  · let q := ‖z‖^2
    let B := bad (k+1) q c
    let U (y : RingIncrements (k+1)) := (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
      shareFactor W (tilt i.1 q) u y
    have hm : Measurable U := ((ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp).mul
      (measurable_ringProfileWeight m k z)).mul (measurable_shareFactor W (measurable_tilt _ _) u)
    have hB : MeasurableSet B := measurableSet_bad _ _ _
    have hEq (y) : ringProfileWeight m k z y *
        (ENNReal.ofReal ((1-u)^m) * countTest W i.1 c f (u,z,y)) =
        B.indicator U y * f z := by
      unfold countTest
      dsimp only
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy,indicator_of_mem hy]
        unfold U shareFactor
        rw [show W-2=m by omega]
        unfold q
        ac_rfl
      · rw [indicator_of_notMem hy,indicator_of_notMem hy]
        simp
    simp_rw [hEq]
    rw [lintegral_mul_const _ (hm.indicator hB),lintegral_indicator hB,
      lintegral_mul_const _ (measurable_ringProfileWeight m k z),← mul_assoc]
    exact mul_le_mul' (h m k hw hk hn z hz i.1 u hu) le_rfl
  · simp [countTest,hSupp z hz]

theorem count_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (A : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W=m+2 → 4≤k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ i : Site (m+2) (k+1),
      ∀ {f : ℂ → ℝ≥0∞}, Measurable f → (∀ z, z∉bulk δ → f z=0) →
        let μ := rightEigenpairCountingMeasure (m+2) (k+1)
        (∫⁻ p,countTest W i.1 c f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
          pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) ≤
          ((m+1:ℕ):ℝ≥0∞) * (ENNReal.ofReal ((W:ℝ)^(-A)) * ∫⁻ p,f p.1 ∂μ) := by
  obtain ⟨c,hc,h⟩ := count_tail_all hδ hδ'
  exact ⟨c,hc,h A⟩

end NHBandPoisson.DirectionRing

