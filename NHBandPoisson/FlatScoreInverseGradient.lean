module

public import NHBandPoisson.FlatScoreLinear

/-! Local gradient control for the inverse Hessian of the quadratic
ring energy. It bounds the error from discarding the bond interaction. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def ringBackwardDifference {ℓ : ℕ} (v : Fin ℓ → ℝ) (i : Fin ℓ) : ℝ :=
  v i-v ((finRotate ℓ).symm i)

theorem flatScoreLinear_ringBackwardDifference (q : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    flatScoreLinear q ℓ (ringBackwardDifference v) =
      ringBackwardDifference (flatScoreLinear q ℓ v) := by
  funext i
  simp only [ringBackwardDifference,flatScoreLinear_apply,
    Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  ring

theorem sum_sq_le_sum_sq_flatScoreLinear_div {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, v i^2) ≤ (∑ i, flatScoreLinear q ℓ v i^2)/(2*δ/9)^2 := by
  let c := 2*δ/9
  let X := ∑ i, v i^2
  let Y := ∑ i, flatScoreLinear q ℓ v i^2
  have hc : 0 < c := by unfold c; positivity
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLow : c*X ≤ ∑ i, v i*flatScoreLinear q ℓ v i :=
    flatScoreLinear_coercive hq hδ.le hδ' hBulk v
  have hCS : (∑ i, v i*flatScoreLinear q ℓ v i)^2 ≤ X*Y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (flatScoreLinear q ℓ v)
  change X ≤ Y/c^2
  rcases hX.eq_or_lt with hZero | hPos
  · rw [← hZero]
    positivity
  · have h := (pow_le_pow_left₀ (mul_nonneg hc.le hX) hLow 2).trans hCS
    have h' : X*(X*c^2) ≤ X*Y := by nlinarith only [h]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    exact (mul_le_mul_iff_of_pos_left hPos).mp h'

theorem sum_sq_ringBackwardDifference_le_flatScoreLinear {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, ringBackwardDifference v i^2) ≤
      (∑ i, ringBackwardDifference (flatScoreLinear q ℓ v) i^2)/(2*δ/9)^2 := by
  simpa only [flatScoreLinear_ringBackwardDifference] using
    sum_sq_le_sum_sq_flatScoreLinear_div hq hδ hδ' hBulk (ringBackwardDifference v)

set_option maxHeartbeats 3800000 in
theorem abs_flatScore_inverseDot_sub_scalarDot {q δ A B : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {ℓ : ℕ} (u v : Fin ℓ → ℝ)
    (hu : (∑ i, ringBackwardDifference u i^2) ≤ A^2)
    (hv : (∑ i, ringBackwardDifference (flatScoreLinear q ℓ v) i^2) ≤ B^2) :
    let a := 2*(1-q)/3
    let b := (2*q-1)/9
    |(∑ i, u i*v i)-(∑ i, u i*flatScoreLinear q ℓ v i)/a| ≤
      |b| * (A*B)/(a*(2*δ/9)) := by
  intro a b
  let c := 2*δ/9
  have ha : 0 < a := by unfold a; linarith
  have hc : 0 < c := by unfold c; positivity
  let U := ∑ i, ringBackwardDifference u i^2
  let V := ∑ i, ringBackwardDifference v i^2
  let D := ∑ i, ringBackwardDifference u i*ringBackwardDifference v i
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV' : V ≤ (B/c)^2 := by
    have h : V ≤ B^2/c^2 := (sum_sq_ringBackwardDifference_le_flatScoreLinear hq hδ hδ' hBulk v).trans
      (div_le_div_of_nonneg_right hv (sq_nonneg c))
    rw [div_pow]
    exact h
  have hD : |D| ≤ A*(B/c) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hA (div_nonneg hB hc.le))
    change D^2 ≤ (A*(B/c))^2
    have hCS : D^2 ≤ U*V :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ringBackwardDifference u) (ringBackwardDifference v)
    rw [mul_pow]
    exact hCS.trans (mul_le_mul hu hV' hV (sq_nonneg A))
  have he : (∑ i, u i*flatScoreLinear q ℓ v i) = a*(∑ i, u i*v i)+b*D := by
    exact flatScoreLinear_dot q u v
  rw [he,show (∑ i, u i*v i)-(a*(∑ i, u i*v i)+b*D)/a = -(b*D)/a by field_simp; ring]
  rw [abs_div,abs_of_pos ha,abs_neg,abs_mul]
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (abs_nonneg b)) ha.le
  exact h.trans_eq (by field_simp; ring)

end NHBandPoisson
