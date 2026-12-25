module

public import PeriodicBands.ComplexGaussianDeterminantRefinedJensen
public import PeriodicBands.ComplexCoefficientProfileAssembly
public import PeriodicBands.ComplexGaussianDeterminantPressure

/-! # Revised Lemma 2.12 for arbitrary complex Gaussian covariances: no boundary term when permanent cost is linear -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

theorem complex_gaussian_determinant_pressure_flat :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} {α : Type*} [DecidableEq α],
      ∀ (laws : Fin N → Fin N → CenteredUnitLaw) [∀ i j, IsGaussian (laws i j).law],
      ∀ (a : Matrix (Fin N) (Fin N) ℂ), ∀ V : Matrix (Fin N) (Fin N) ℝ, ∀ rows cols : Fin N → α,
      Function.Injective rows → Function.Injective cols →
      (∀ i j, ‖a i j‖ ^ 2 = V i j) → (∀ i j, 0 ≤ V i j) → (∀ i, (∑ j, V i j) ≤ 1) → (∀ j, (∑ i, V i j) ≤ 1) →
      ∀ (z : ℂ) {width : ℕ}, 36 ≤ width → ∀ C₀ C₁ : ℝ, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ i j, V i j ≤ C₀ / width) → 0 < N →
      0 < Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2)) →
      -Real.log (Matrix.permanent (normalizedAddedProfile V (matchingVarianceMask rows cols) (‖z‖ ^ 2))) ≤ C₁ * N →
      let μ := complexFlatEntryMeasure (fun p => laws p.1 p.2)
      let p := fun x => (complexCoefficientProfileMatrix a (matchingGaussianShift rows cols z) x).det
      let D := N * gaussianCycleError C₀ C₁ width + Real.log 8
      Integrable (fun x => Real.log ‖p x‖) μ ∧
      0 ≤ Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - ∫ x, Real.log ‖p x‖ ∂μ ∧
      Real.log (∫ x, ‖p x‖ ^ 2 ∂μ) / 2 - (∫ x, Real.log ‖p x‖ ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (D / c)) + D / c := by
  obtain ⟨c, hc, hPressure⟩ := complex_gaussian_determinant_pressure
  refine ⟨c, hc, ?_⟩
  intro N α _ laws _ a V rows cols hRows hCols hNoise hV hRow hCol z width hWidth C₀ C₁ hC₀ hC₁ hEntry hN hPositive hPer
  dsimp only
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let ν := complexFlatEntryMeasure (fun p => laws p.1 p.2)
  let T : (Fin N → Fin N → ℂ) → (Fin N × Fin N → ℂ) := Function.uncurry
  let p := fun x => (complexCoefficientProfileMatrix a (matchingGaussianShift rows cols z) x).det
  have hp : Measurable p := by
    unfold p complexCoefficientProfileMatrix
    fun_prop
  have hMP : MeasurePreserving T μ ν :=
    independent_rows_uncurry_measurePreserving (fun p : Fin N × Fin N => (laws p.1 p.2).law)
  have hPoint (x : Fin N → Fin N → ℂ) :
      Matrix.det (fun i j => matchingGaussianShift rows cols z i j + a i j * x i j) = p (T x) := by
    congr 1
    funext i j
    exact add_comm _ _
  have h := hPressure laws a V rows cols hRows hCols hNoise hV hRow hCol z hWidth C₀ C₁
    hC₀ hC₁ hEntry hN hPositive hPer
  simp_rw [hPoint] at h
  have hMoment := integral_comp_measurePreserving hMP (hp.norm.pow_const 2).aestronglyMeasurable
  have hMean := integral_comp_measurePreserving hMP hp.norm.log.aestronglyMeasurable
  change (∫ x, ‖p (T x)‖ ^ 2 ∂μ) = ∫ x, ‖p x‖ ^ 2 ∂ν at hMoment
  change (∫ x, Real.log ‖p (T x)‖ ∂μ) = ∫ x, Real.log ‖p x‖ ∂ν at hMean
  rw [hMoment, hMean] at h
  exact ⟨(hMP.integrable_comp hp.norm.log.aestronglyMeasurable).mp h.1, h.2⟩

end PeriodicBands
