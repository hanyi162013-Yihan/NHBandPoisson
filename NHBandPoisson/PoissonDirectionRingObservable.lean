module

public import NHBandPoisson.PoissonDirectionRingProbability

/-! An open condition on a marked vector that can be read from its
logarithmic increments whenever all masses are positive. A single test
works for arbitrary such sets, including events depending on the energy. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


structure OpenProfileEvent (W ℓ : ℕ) where
  vector : Set (ℂ × BandVector W ℓ)
  open_vector : IsOpen vector
  profile : ℂ → Set (RingIncrements ℓ)
  measurable_profile : MeasurableSet {p : ℂ × RingIncrements ℓ | p.2 ∈ profile p.1}

namespace OpenProfileEvent

variable {W m k : ℕ}

def Compatible (E : OpenProfileEvent W (k+1)) :=
  ∀ (z : ℂ) (v : BandVector W (k+1)), (∀ j,0 < blockMass v j) →
    (pinnedIncrementEquiv k (logMassProfile v) ∈ E.profile z ↔ (z,v) ∈ E.vector)

theorem measurable_section (E : OpenProfileEvent W ℓ) (z : ℂ) :
    MeasurableSet (E.profile z) :=
  (measurable_const (a:=z) |>.prodMk measurable_id) E.measurable_profile

def test (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (f : ℂ → ℝ≥0∞)
    (p : ℝ × ℂ × RingIncrements ℓ) : ℝ≥0∞ :=
  (E.profile p.2.1).indicator
    (fun y ↦ ENNReal.ofReal (Real.exp ‖y.val‖) *
      (ENNReal.ofReal (Real.exp (p.1*W*tilt i.1 (‖p.2.1‖^2) y)) * f p.2.1)) p.2.2

theorem measurable_test (i : Site W ℓ) (E : OpenProfileEvent W ℓ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) : Measurable (test i E f) := by
  let X := ℝ × ℂ × RingIncrements ℓ
  let B : Set X := {p | p.2.2 ∈ E.profile p.2.1}
  have hz : Measurable (fun p : X ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : X ↦ p.2.2) := measurable_snd.comp measurable_snd
  have ht (j) : Measurable (fun p : X ↦ tilt j (‖p.2.1‖^2) p.2.2) := by
    unfold tilt ratio neighborhoodRatio
    have hv (j : Fin ℓ) := (measurable_pi_apply j).comp (measurable_subtype_coe.comp hy)
    exact ((hz.norm.pow_const 2).const_mul _).div
      ((measurable_const.add (hv _).neg.exp).add (hv _).exp)
  have hB : MeasurableSet B := measurable_snd E.measurable_profile
  let G (p : X) := ENNReal.ofReal (Real.exp ‖p.2.2.val‖) *
    (ENNReal.ofReal (Real.exp (p.1*W*tilt i.1 (‖p.2.1‖^2) p.2.2)) * f p.2.1)
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp
    (measurable_subtype_coe.comp hy).norm.exp).mul
    ((ENNReal.measurable_ofReal.comp (((measurable_fst.mul_const _).mul (ht i.1)).exp)).mul (hf.comp hz))
  have hEq : test i E f = B.indicator G := by
    funext p
    unfold test
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      change p.2.2 ∈ E.profile p.2.1 at hp
      rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      change p.2.2 ∉ E.profile p.2.1 at hp
      rw [indicator_of_notMem hp]
  rw [hEq]
  exact hG.indicator hB

def Tail (E : OpenProfileEvent (m+2) (k+1)) (δ : ℝ) (i : Site (m+2) (k+1)) (D : ℝ≥0∞) :=
  ∀ z ∈ bulk δ, ∀ u ∈ Ioo (0:ℝ) 1,
    (∫⁻ y in E.profile z, (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
      shareFactor (m+2) (tilt i.1 (‖z‖^2)) u y ∂pinnedIncrementMeasure k) ≤
    D * ∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k

set_option maxHeartbeats 900000 in
theorem count_le {δ : ℝ} (hk : 4≤k+1) (i : Site (m+2) (k+1))
    {E : OpenProfileEvent (m+2) (k+1)} {D : ℝ≥0∞} (hD : D ≠ ⊤) (h : E.Tail δ i D)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) (hSupp : ∀ z, z∉bulk δ → f z=0) :
    let μ := rightEigenpairCountingMeasure (m+2) (k+1)
    (∫⁻ p,test i E f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
      pinnedIncrementEquiv k (markedLogMassProfile p.2)) ∂μ) ≤
      ((m+1:ℕ):ℝ≥0∞) * (D * ∫⁻ p,f p.1 ∂μ) := by
  let W := m+2
  apply counting_beta_le hk i hf (measurable_test i E hf) hD
  intro u hu z
  by_cases hz : z∈bulk δ
  · let q := ‖z‖^2
    let B := E.profile z
    let U (y : RingIncrements (k+1)) := (ENNReal.ofReal (Real.exp ‖y.val‖)*ringProfileWeight m k z y)*
      shareFactor W (tilt i.1 q) u y
    have hm : Measurable U := ((ENNReal.measurable_ofReal.comp measurable_subtype_coe.norm.exp).mul
      (measurable_ringProfileWeight m k z)).mul (measurable_shareFactor W (measurable_tilt _ _) u)
    have hB : MeasurableSet B := E.measurable_section z
    have hEq (y) : ringProfileWeight m k z y *
        (ENNReal.ofReal ((1-u)^m) * test i E f (u,z,y)) =
        B.indicator U y * f z := by
      unfold test
      dsimp only
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy,indicator_of_mem hy]
        unfold U shareFactor
        rw [show W-2=m by unfold W; omega]
        unfold q
        ac_rfl
      · rw [indicator_of_notMem hy,indicator_of_notMem hy]
        simp
    simp_rw [hEq]
    rw [lintegral_mul_const _ (hm.indicator hB),lintegral_indicator hB,
      lintegral_mul_const _ (measurable_ringProfileWeight m k z),← mul_assoc]
    exact mul_le_mul' (h z hz u hu) le_rfl
  · simp [test,hSupp z hz]

end OpenProfileEvent


end NHBandPoisson.DirectionRing

