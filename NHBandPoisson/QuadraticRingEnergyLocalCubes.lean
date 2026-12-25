module

public import NHBandPoisson.QuadraticRingEnergyRemainder
public import NHBandPoisson.RingFlatScoreBounds
public import NHBandPoisson.RingGibbsGaussianTilt

/-! The remainder in the quadratic ring energy is controlled by
the sum of the cubes of the individual increments. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

private theorem three_mul_mul_sq_le_add_cubes {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3*(a*b^2) ≤ a^3+2*b^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity)]

set_option maxHeartbeats 4300000 in
theorem exists_periodicEnergy_cubic_error_sum :
    ∃ C > (0:ℝ), ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
      ∀ {ℓ : ℕ} (y : Fin ℓ → ℝ), (∀ i, |y i| ≤ 1) →
        |periodicEnergy q y-quadraticRingEnergy q y| ≤ C*∑ i, |y i|^3 := by
  obtain ⟨B,hB,hLocal⟩ := exists_periodicScore_local_quadratic_error
  refine ⟨3*B,by positivity,?_⟩
  intro q hq hq' ℓ y hy
  apply abs_periodicEnergy_sub_quadraticRingEnergy_le_of_scoreBound
  intro t ht
  let e := finRotate ℓ
  let v (i : Fin ℓ) := t*y i
  let D (i : Fin ℓ) := periodicScore q v i-flatScoreLinear q ℓ v i
  have hv (i : Fin ℓ) : |v i| ≤ 1 := by
    unfold v
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (hy i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hS (i : Fin ℓ) : (v i)^2 ≤ |y i|^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _
    unfold v
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hLocal' (i : Fin ℓ) : |D i| ≤ B*(|y (e.symm i)|^2+|y i|^2+|y (e i)|^2) :=
    (hLocal q hq hq' v hv i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hS _) (hS _)) (hS _)) hB.le)
  have hPoint (i : Fin ℓ) : |y i*D i| ≤
      B*((5/3)*|y i|^3+(2/3)*|y (e.symm i)|^3+(2/3)*|y (e i)|^3) := by
    have hPrev := three_mul_mul_sq_le_add_cubes (abs_nonneg (y i)) (abs_nonneg (y (e.symm i)))
    have hNext := three_mul_mul_sq_le_add_cubes (abs_nonneg (y i)) (abs_nonneg (y (e i)))
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hLocal' i) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith only [hPrev,hNext,
      show |y i| * (|y (e.symm i)|^2+|y i|^2+|y (e i)|^2) =
        |y i| * |y (e.symm i)|^2+|y i|^3+|y i| * |y (e i)|^2 by ring]
  change |∑ i, y i*D i| ≤ _
  calc
    _ ≤ ∑ i, |y i*D i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B*((5/3)*|y i|^3+(2/3)*|y (e.symm i)|^3+(2/3)*|y (e i)|^3) :=
      Finset.sum_le_sum fun i _ ↦ hPoint i
    _ = _ := by
      simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
        Equiv.sum_comp e.symm (fun i ↦ |y i|^3),Equiv.sum_comp e (fun i ↦ |y i|^3)]
      ring

theorem exists_abs_ringGibbsLogRatio_le_sum_cubes :
    ∃ C > (0:ℝ), ∀ {ℓ : ℕ} (q W L : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ W →
      ∀ (H : RingIncrements ℓ → ℝ),
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ y : RingIncrements ℓ, (∀ i, |y.val i| ≤ 1) →
        |ringGibbsLogRatio q W H y| ≤ C*W*(∑ i, |y.val i|^3)+L*(∑ i, |y.val i|) := by
  obtain ⟨C,hC,hV⟩ := exists_periodicEnergy_cubic_error_sum
  refine ⟨C,hC,?_⟩
  intro ℓ q W L hq hq' hW H hLip y hy
  have hH : |H y-H 0| ≤ L*∑ i, |y.val i| := by
    have h₁ := hLip y 0
    have h₂ := hLip 0 y
    change H y-H 0 ≤ L*∑ i, |y.val i-0| at h₁
    change H 0-H y ≤ L*∑ i, |0-y.val i| at h₂
    simp only [sub_zero] at h₁
    simp only [zero_sub,abs_neg] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩
  rw [show ringGibbsLogRatio q W H y =
    -W*(periodicEnergy q y.val-quadraticRingEnergy q y.val)+(H y-H 0) by
      unfold ringGibbsLogRatio
      ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg hW]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hV q hq hq' y.val hy) hW) hH).trans_eq (by ring)

end NHBandPoisson
