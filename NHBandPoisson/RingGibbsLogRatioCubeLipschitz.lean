module

public import NHBandPoisson.RingGibbsGaussianTilt

/-! On a small cube the difference between the nonlinear and quadratic
log weights has coordinate slopes controlled by the quadratic score
remainder and the slopes of the log prefactor. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem quadraticRingEnergy_add_smul (q : ℝ) {ℓ : ℕ} (x v : Fin ℓ → ℝ) (t : ℝ) :
    quadraticRingEnergy q (x+t • v) =
      quadraticRingEnergy q x+t*(∑ i, v i*flatScoreLinear q ℓ x i)+t^2*quadraticRingEnergy q v := by
  have h (i : Fin ℓ) :
      flatScoreLinear q ℓ (x+t • v) i = flatScoreLinear q ℓ x i+t*flatScoreLinear q ℓ v i := by
    rw [map_add,map_smul]
    rfl
  unfold quadraticRingEnergy
  simp only [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [add_mul,mul_add,Finset.sum_add_distrib,
    show ∀ a b : ℝ, a*(t*b) = t*(a*b) by intros; ring,
    show ∀ a b : ℝ, t*a*b = t*(a*b) by intros; ring,← Finset.mul_sum]
  rw [flatScoreLinear_symmetric q x v]
  ring

theorem hasDerivAt_quadraticRingEnergy_along (q : ℝ) {ℓ : ℕ} (x v : Fin ℓ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ quadraticRingEnergy q (fun i ↦ x i+s*v i))
      (∑ i, v i*flatScoreLinear q ℓ (fun j ↦ x j+t*v j) i) t := by
  have h (s : ℝ) :
      quadraticRingEnergy q (fun i ↦ x i+s*v i) =
        quadraticRingEnergy q x+s*(∑ i, v i*flatScoreLinear q ℓ x i)+s^2*quadraticRingEnergy q v :=
    quadraticRingEnergy_add_smul q x v s
  simp_rw [h]
  have hD (i : Fin ℓ) :
      flatScoreLinear q ℓ (fun j ↦ x j+t*v j) i = flatScoreLinear q ℓ x i+t*flatScoreLinear q ℓ v i := by
    change flatScoreLinear q ℓ (x+t • v) i = _
    rw [map_add,map_smul]
    rfl
  simp_rw [hD,mul_add,Finset.sum_add_distrib,
    show ∀ a b : ℝ, a*(t*b) = t*(a*b) by intros; ring,← Finset.mul_sum]
  convert
    ((((hasDerivAt_id t).mul_const (∑ i, v i*flatScoreLinear q ℓ x i)).const_add
      (quadraticRingEnergy q x)).add (((hasDerivAt_id t).pow 2).mul_const (quadraticRingEnergy q v))) using 1
  · funext s
    simp only [Pi.add_apply,Pi.pow_apply,id_eq]
  · simp [quadraticRingEnergy]
    ring

set_option maxHeartbeats 6600000 in
theorem exists_ringGibbsLogRatio_cube_abs_sub_le :
    ∃ C > (0:ℝ), ∀ {ℓ : ℕ} (q W L r : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ W → 0 ≤ r → r ≤ 1 →
      ∀ H : RingIncrements ℓ → ℝ,
        (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
        ∀ x y : RingIncrements ℓ, (∀ i, |x.val i| ≤ r) → (∀ i, |y.val i| ≤ r) →
          |ringGibbsLogRatio q W H y-ringGibbsLogRatio q W H x| ≤
            (W*C*r^2+L)*(∑ i, |y.val i-x.val i|) := by
  obtain ⟨C,hC,hScore⟩ := exists_periodicScore_quadratic_error
  refine ⟨C,hC,?_⟩
  intro ℓ q W L r hq hq' hW hr hr' H hLip x y hx hy
  let v (i : Fin ℓ) := y.val i-x.val i
  let z (t : ℝ) (i : Fin ℓ) := x.val i+t*v i
  let F (t : ℝ) := periodicEnergy q (z t)-quadraticRingEnergy q (z t)
  let D (t : ℝ) (i : Fin ℓ) := periodicScore q (z t) i-flatScoreLinear q ℓ (z t) i
  have hDer (t : ℝ) : HasDerivAt F (∑ i, v i*D t i) t := by
    have h := (periodicEnergy_firstDerivative q x.val v t).sub
      (hasDerivAt_quadraticRingEnergy_along q x.val v t)
    rw [show (∑ i, v i*D t i) = (∑ i, v i*periodicScore q (z t) i)-
      (∑ i, v i*flatScoreLinear q ℓ (z t) i) by simp only [D,mul_sub,Finset.sum_sub_distrib]]
    exact h
  have hBound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |∑ i, v i*D t i| ≤ C*r^2*(∑ i, |v i|) := by
    have hZ (i : Fin ℓ) : |z t i| ≤ r := by
      have he : z t i = (1-t)*x.val i+t*y.val i := by unfold z v; ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hy i) ht.1)).trans_eq (by ring)
    calc
      _ ≤ ∑ i, |v i*D t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (C*r^2)*|v i| := by
        simp only [abs_mul,mul_comm (C*r^2)]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hScore q r hq hq' hr hr' (z t) hZ i) (abs_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  have hV := abs_sub_le_of_derivativeBound_on_segment (f:=F) (h:=1) zero_le_one
    (fun t ht ↦ ⟨_,hDer t,hBound t ht⟩)
  have h₀ : z 0 = x.val := by funext i; simp [z]
  have h₁ : z 1 = y.val := by funext i; simp [z,v]
  simp only [F,h₀,h₁,mul_one] at hV
  have hH : |H y-H x| ≤ L*∑ i, |v i| := by
    have hp := hLip y x
    have hn := hLip x y
    simp_rw [abs_sub_comm (x.val _)] at hn
    exact abs_le.mpr ⟨by linarith only [hn],hp⟩
  have he : ringGibbsLogRatio q W H y-ringGibbsLogRatio q W H x =
      -W*((periodicEnergy q y.val-quadraticRingEnergy q y.val)-
        (periodicEnergy q x.val-quadraticRingEnergy q x.val))+(H y-H x) := by
    unfold ringGibbsLogRatio
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hW]
  exact (add_le_add (mul_le_mul_of_nonneg_left hV hW) hH).trans_eq (by unfold v; ring)

end NHBandPoisson
