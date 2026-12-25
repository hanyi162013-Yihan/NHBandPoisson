module

public import NHBandPoisson.GinibreGaussianHermitianTails

/-! The Gaussian quadratic-form Chernoff estimate gives the same
two-sided tail for a gamma block mass of any positive integer width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem ginibreCenteredHermitianQuadratic_one_eq_mass (k : ℕ) (x : Fin (k+1)→ℂ) :
    ginibreCenteredHermitianQuadratic (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) x=
      directionLengthSq x-(k+1:ℝ) := by
  unfold ginibreCenteredHermitianQuadratic directionLengthSq
  rw [Matrix.one_mulVec,Matrix.trace_one]
  simp only [dotProduct,Pi.star_apply,Complex.re_sum,Fintype.card_fin,Nat.cast_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  have h := Complex.mul_conj (x i)
  change x i*star (x i)=_ at h
  rw [h,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

set_option maxHeartbeats 4300000 in
theorem measure_abs_gammaBlockMass_deviation_ge_le (k : ℕ) {t : ℝ} (ht : 0≤t) :
    let W := (k+1:ℝ)
    gammaMeasure W 1 {y | W*t≤|y-W|}≤2*ENNReal.ofReal (Real.exp (-W*min (t^2) t/8)) := by
  intro W
  let μ := Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))
  let F := directionLengthSq (I:=Fin (k+1))
  let B : Set ℝ := {y | W*t≤|y-W|}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hF : Measurable F := continuous_directionLengthSq.measurable
  have hMap : μ.map F=gammaMeasure W 1 := by
    simpa only [W,Nat.cast_succ] using standardGaussianBlockMass_map k
  change gammaMeasure W 1 B≤_
  rw [← hMap,Measure.map_apply hF hB]
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := 1
  have hA : A.IsHermitian := Matrix.isHermitian_one
  have hNorm : ‖A‖≤1 := by simp [A]
  have he : F ⁻¹' B={x | W*t≤|ginibreCenteredHermitianQuadratic A x|} := by
    ext x
    change W*t≤|F x-W| ↔ W*t≤|ginibreCenteredHermitianQuadratic A x|
    rw [ginibreCenteredHermitianQuadratic_one_eq_mass k x]
  rw [he]
  simpa only [W,Fintype.card_fin,Nat.cast_succ] using
    measure_abs_ginibreCenteredHermitianQuadratic_ge_le A hA hNorm ht

end NHBandPoisson
