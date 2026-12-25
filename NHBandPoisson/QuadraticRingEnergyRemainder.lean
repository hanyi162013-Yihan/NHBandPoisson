module

public import NHBandPoisson.ScoreLinearization
public import NHBandPoisson.PathUniformShift

/-! Uniform cubic control of the error from replacing the ring
energy by its quadratic expansion at flat block masses. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def quadraticRingEnergy (q : ℝ) {ℓ : ℕ} (y : Fin ℓ → ℝ) : ℝ :=
  (∑ i, y i*flatScoreLinear q ℓ y i)/2

theorem quadraticRingEnergy_eq (q : ℝ) {ℓ : ℕ} (y : Fin ℓ → ℝ) :
    quadraticRingEnergy q y = (1-q)/3*(∑ i, y i^2)+(2*q-1)/18*
      ∑ i, (y i-y ((finRotate ℓ).symm i))^2 := by
  rw [quadraticRingEnergy,flatScoreLinear_dot]
  simp_rw [← pow_two]
  ring

set_option maxHeartbeats 5300000 in
theorem abs_periodicEnergy_sub_quadraticRingEnergy_le_of_scoreBound
    (q : ℝ) {ℓ : ℕ} (y : Fin ℓ → ℝ) (B : ℝ)
    (hBound : ∀ t ∈ Icc (0:ℝ) 1,
      |∑ i, y i*(periodicScore q (fun j ↦ t*y j) i-flatScoreLinear q ℓ (fun j ↦ t*y j) i)| ≤ B) :
    |periodicEnergy q y-quadraticRingEnergy q y| ≤ B := by
  let Q := quadraticRingEnergy q y
  let v (t : ℝ) (i : Fin ℓ) := t*y i
  let D (t : ℝ) (i : Fin ℓ) := periodicScore q (v t) i-flatScoreLinear q ℓ (v t) i
  let f (t : ℝ) := periodicEnergy q (v t)-t^2*Q
  have hF (t : ℝ) : HasDerivAt f (∑ i, y i*D t i) t := by
    have hV : HasDerivAt (fun u ↦ periodicEnergy q (v u)) (∑ i, y i*periodicScore q (v t) i) t := by
      simpa only [v,Pi.zero_apply,zero_add] using
        periodicEnergy_firstDerivative q (0 : Fin ℓ → ℝ) y t
    have hQ : HasDerivAt (fun u : ℝ ↦ u^2*Q) (2*t*Q) t := by
      convert ((hasDerivAt_id t).pow 2).mul_const Q using 1
      · rfl
      · simp
    have hEq : (∑ i, y i*D t i) = (∑ i, y i*periodicScore q (v t) i)-2*t*Q := by
      have hLin (i : Fin ℓ) : flatScoreLinear q ℓ (v t) i = t*flatScoreLinear q ℓ y i :=
        congrFun ((flatScoreLinear q ℓ).map_smul t y) i
      unfold D Q quadraticRingEnergy
      simp_rw [mul_sub,Finset.sum_sub_distrib,hLin,
        show ∀ i : Fin ℓ, y i*(t*flatScoreLinear q ℓ y i) = t*(y i*flatScoreLinear q ℓ y i) by
          intro i; ring]
      rw [← Finset.mul_sum]
      ring
    rw [hEq]
    exact hV.sub hQ
  have h := abs_sub_le_of_derivativeBound_on_segment (h:=1) zero_le_one
    (f:=f) (C:=B) (fun t ht ↦ ⟨_,hF t,hBound t ht⟩)
  have hZero : periodicEnergy q (fun _ : Fin ℓ ↦ (0:ℝ)) = 0 := periodicEnergy_zero q ℓ
  simpa only [f,v,Q,one_pow,one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_mul,hZero,sub_zero,mul_one] using h

set_option maxHeartbeats 5300000 in
theorem exists_periodicEnergy_cubic_error :
    ∃ C > (0:ℝ), ∀ (q r : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      ∀ {ℓ : ℕ} (y : Fin ℓ → ℝ), (∀ i, |y i| ≤ r) →
        |periodicEnergy q y-quadraticRingEnergy q y| ≤ C*(ℓ:ℝ)*r^3 := by
  obtain ⟨C,hC,hScore⟩ := exists_periodicScore_quadratic_error
  refine ⟨C,hC,?_⟩
  intro q r hq hq' hr hr' ℓ y hy
  apply abs_periodicEnergy_sub_quadraticRingEnergy_le_of_scoreBound
  intro t ht
  let v (i : Fin ℓ) := t*y i
  let D (i : Fin ℓ) := periodicScore q v i-flatScoreLinear q ℓ v i
  change |∑ i, y i*D i| ≤ _
  have hCube (i : Fin ℓ) : |v i| ≤ r := by
    change |t*y i| ≤ r
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (hy i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBound (i : Fin ℓ) : |D i| ≤ C*r^2 := hScore q r hq hq' hr hr' (v) hCube i
  calc
    _ ≤ ∑ i, |y i*D i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin ℓ, r*(C*r^2) := by
      simp_rw [abs_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (hy i) (hBound i)
        (abs_nonneg _) hr
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem exists_gibbs_logWeight_sub_quadratic_bound :
    ∃ C > (0:ℝ), ∀ {ℓ : ℕ} (q W L r : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ W → 0 ≤ L →
      0 ≤ r → r ≤ 1 → ∀ (H : RingIncrements ℓ → ℝ),
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ y : RingIncrements ℓ, (∀ i, |y.val i| ≤ r) →
        |(-W*periodicEnergy q y.val+H y)-(-W*quadraticRingEnergy q y.val+H 0)| ≤
          W*C*(ℓ:ℝ)*r^3+L*(ℓ:ℝ)*r := by
  obtain ⟨C,hC,hE⟩ := exists_periodicEnergy_cubic_error
  refine ⟨C,hC,?_⟩
  intro ℓ q W L r hq hq' hW hL hr hr' H hLip y hy
  have hV := hE q r hq hq' hr hr' y.val hy
  have hH : |H y-H 0| ≤ L*∑ i, |y.val i| := by
    have h₁ := hLip y 0
    have h₂ := hLip 0 y
    change H y-H 0 ≤ L*∑ i, |y.val i-0| at h₁
    change H 0-H y ≤ L*∑ i, |0-y.val i| at h₂
    simp only [sub_zero] at h₁
    simp only [zero_sub,abs_neg] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩
  have hSum : (∑ i, |y.val i|) ≤ (ℓ:ℝ)*r := by
    calc
      _ ≤ ∑ _ : Fin ℓ, r := Finset.sum_le_sum fun i _ ↦ hy i
      _ = _ := by simp [nsmul_eq_mul]
  rw [show (-W*periodicEnergy q y.val+H y)-(-W*quadraticRingEnergy q y.val+H 0) =
    -W*(periodicEnergy q y.val-quadraticRingEnergy q y.val)+(H y-H 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg hW]
  have hA := mul_le_mul_of_nonneg_left hV hW
  have hB := hH.trans (mul_le_mul_of_nonneg_left hSum hL)
  exact (add_le_add hA hB).trans_eq (by ring)

end NHBandPoisson
