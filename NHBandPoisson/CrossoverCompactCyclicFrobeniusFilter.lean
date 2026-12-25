module

public import NHBandPoisson.CrossoverCompactBridgeFrobeniusLag
public import NHBandPoisson.CrossoverScalarPairLagLimits
public import NHBandPoisson.CrossoverCompactGaussianFilter

/-! Filtering an empirical Frobenius lag convolves the raw lag
averages with the same cyclic covariance as the scalar Gaussian AR law. -/

@[expose] public noncomputable section

open scoped BigOperators Fin.CommRing

namespace NHBandPoisson

variable {k L : ℕ} [NeZero L]
local notation "J" => Fin L
local notation "V" => (Fin k × Fin k → ℝ)

def crossoverCompactCyclicFrobeniusFilter (w : ℕ → ℝ) (z : J → V) (i : J) : V :=
  ∑ u : J, w u.val • z (i-u)

omit [NeZero L] in
private theorem crossoverCompactFrobeniusDot_filter (w : ℕ → ℝ) (z : J → V) (i j : J) :
    crossoverCompactFrobeniusDot (crossoverCompactCyclicFrobeniusFilter w z i)
      (crossoverCompactCyclicFrobeniusFilter w z j) =
      ∑ u : J, ∑ v : J, w u.val*w v.val*crossoverCompactFrobeniusDot (z (i-u)) (z (j-v)) := by
  unfold crossoverCompactFrobeniusDot crossoverCompactCyclicFrobeniusFilter
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h (p : Fin k × Fin k) :
      (∑ u : J,w u.val*z (i-u) p)*(∑ v : J,w v.val*z (j-v) p) =
      ∑ u : J, ∑ v : J, w u.val*w v.val*(z (i-u) p*z (j-v) p) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

set_option maxHeartbeats 5400000 in
theorem crossoverCompactFrobeniusLagSum_filter (w : ℕ → ℝ) (d : J) (z : J → V) :
    crossoverCompactFrobeniusLagSum d (crossoverCompactCyclicFrobeniusFilter w z) =
      ∑ j : J, crossoverScalarFilterLagCovariance L w (d-j).val *
        crossoverCompactFrobeniusLagSum j z := by
  let S (j : J) := crossoverCompactFrobeniusLagSum j z
  have hInner (u v : J) :
      (∑ i, crossoverCompactFrobeniusDot (z (i-u)) (z (i+d-v)))=S (d+u-v) := by
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun i : J ↦
      crossoverCompactFrobeniusDot (z (i-u)) (z (i+d-v)))]
    unfold S crossoverCompactFrobeniusLagSum
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    congr 2
    abel
  have hOut : crossoverCompactFrobeniusLagSum d (crossoverCompactCyclicFrobeniusFilter w z) =
      ∑ u : J, ∑ v : J, w u.val*w v.val*S (d+u-v) := by
    unfold crossoverCompactFrobeniusLagSum
    simp only [crossoverCompactFrobeniusDot_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hInner]
  have hShift (u : J) :
      (∑ v : J,w u.val*w v.val*S (d+u-v)) =
      ∑ j : J,w u.val*w (u+(d-j)).val*S j := by
    let e : J ≃ J := (Equiv.neg J).trans (Equiv.addLeft (d+u))
    rw [← Equiv.sum_comp e (fun v ↦ w u.val*w v.val*S (d+u-v))]
    apply Finset.sum_congr rfl
    intro j _
    have he : e j=u+(d-j) := by
      change d+u+(-j)=u+(d-j)
      abel
    have hj : d+u-e j=j := by rw [he]; abel
    rw [hj,he]
  simp only [hOut,hShift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, crossoverScalarFilterLagCovariance_eq_fin_sum]
  have hRound : Fin.ofNat L (d-j).val=d-j := Fin.ext (Nat.mod_eq_of_lt (d-j).isLt)
  rw [hRound]

theorem crossoverCompactCyclicFrobeniusFilter_AR_eq (q : ℝ) (hq : 0≤q) (hBulk : q<1)
    (z : J → V) (i : J) :
    let a := ginibreAngularIncrementWeight q
    let b := 1-a
    crossoverCompactCyclicFrobeniusFilter (crossoverScalarARWeight q L) z i =
      (Real.sqrt (2*(1-q)/3))⁻¹ •
        ginibreCyclicLinearFilterInverse (finRotate L).symm a b L z i := by
  intro a b
  unfold crossoverCompactCyclicFrobeniusFilter ginibreCyclicLinearFilterInverse ginibreCyclicGeometricSum
  simp only [Finset.smul_sum, smul_smul, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hStep : ((finRotate L).symm^[j.val]) i=i-j := by
    rw [← Equiv.Perm.coe_pow,finRotate_symm_pow_apply_sub_cast,
      show Fin.ofNat L j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  rw [hStep]
  rw [crossoverScalarARWeight_eq_compact q hq hBulk, mul_assoc]

end NHBandPoisson
