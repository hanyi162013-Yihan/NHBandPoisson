module

public import NHBandPoisson.GinibreClippedShift
public import NHBandPoisson.GinibreCyclicClippedGradient

/-! Completing the square absorbs the shifted cubic into the quadratic
energy and a clipped quartic penalty at the original field. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ (J × K)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

set_option maxHeartbeats 2400000 in
theorem sum_norm_ginibreAdjacentClip_pow_four_le (e : Equiv.Perm J) {T : ℝ} (hT : 0<T)
    (x : V) :
    (∑ i, ‖ginibreEuclideanClip T (ginibreAdjacentCoordinateMap (K:=K) e i x)‖^4) ≤
      2*(Fintype.card (Fin 2 × K):ℝ) * ∑ j, min ((x j)^4) ((2*T)^2*(x j)^2) := by
  let d := (Fintype.card (Fin 2 × K):ℝ)
  let p (j : J × K) := min ((x j)^4) ((2*T)^2*(x j)^2)
  calc
    _ ≤ ∑ i, d * ∑ j, p (ginibreAdjacentCoordinateIndex e i j) :=
      Finset.sum_le_sum fun i _ ↦ norm_ginibreEuclideanClip_pow_four_le hT
        (ginibreAdjacentCoordinateMap (K:=K) e i x)
    _ = _ := by rw [← Finset.mul_sum,sum_ginibreAdjacentCoordinateIndex]; ring

set_option maxHeartbeats 3500000 in
theorem ginibreAdjacentSum_shift_abs_le (e : Equiv.Perm J) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {T C : ℝ} (hT : 0<T) (hC : 0≤C)
    (hD : ∀ z, ‖fderiv ℝ f z‖≤C*‖ginibreEuclideanClip T z‖^2)
    (x u : V) :
    |ginibreAdjacentSum e f (x+u)-ginibreAdjacentSum e f x| ≤
      C*(∑ i, ‖ginibreAdjacentCoordinateMap (K:=K) e i u‖ *
        ‖ginibreEuclideanClip T (ginibreAdjacentCoordinateMap (K:=K) e i x)‖^2) +
      (4*C*(2*T*Real.sqrt (Fintype.card (Fin 2 × K):ℝ)))*‖u‖^2 := by
  let L (i : J) := ginibreAdjacentCoordinateMap (K:=K) e i
  let M := 2*T*Real.sqrt (Fintype.card (Fin 2 × K):ℝ)
  let g (i : J) := ‖ginibreEuclideanClip T (L i x)‖^2
  let d (i : J) := ‖L i u‖
  unfold ginibreAdjacentSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (C*d i*g i+2*C*M*(d i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      change |f (L i (x+u))-f (L i x)|≤_
      rw [map_add]
      exact abs_sub_ginibreClippedFunction_le hf hT hC hD (L i x) (L i u)
    _ = _ := by
      simp_rw [mul_assoc C (d _) (g _),Finset.sum_add_distrib,← Finset.mul_sum]
      have hd : (∑ i, (d i)^2)=2*‖u‖^2 := sum_ginibreAdjacentCoordinateMap_norm_sq e u
      rw [hd]
      unfold d g L M
      ring

set_option maxHeartbeats 3500000 in
theorem ginibreAdjacentSum_shift_sub_quadratic_le (e : Equiv.Perm J)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {T C κ : ℝ} (hT : 0<T) (hC : 0≤C) (hκ : 0<κ)
    (hD : ∀ z, ‖fderiv ℝ f z‖≤C*‖ginibreEuclideanClip T z‖^2)
    (hSmall : 4*C*(2*T*Real.sqrt (Fintype.card (Fin 2 × K):ℝ))≤κ/2)
    (x u : V) :
    ginibreAdjacentSum e f x-ginibreAdjacentSum e f (x+u)-κ*‖u‖^2 ≤
      (C^2/κ)*(2*(Fintype.card (Fin 2 × K):ℝ)) * ∑ j, min ((x j)^4) ((2*T)^2*(x j)^2) := by
  let d (i : J) := ‖ginibreAdjacentCoordinateMap (K:=K) e i u‖
  let g (i : J) := ‖ginibreEuclideanClip T (ginibreAdjacentCoordinateMap (K:=K) e i x)‖^2
  let a := 4*C*(2*T*Real.sqrt (Fintype.card (Fin 2 × K):ℝ))
  have hYoung (i : J) : C*(d i*g i)≤(κ/4)*(d i)^2+(C^2/κ)*(g i)^2 := by
    apply (le_of_mul_le_mul_left ?_ hκ)
    rw [mul_add]
    have h : κ*(C^2/κ*((g i)^2)) = C^2*((g i)^2) := by field_simp
    rw [h]
    nlinarith only [sq_nonneg (κ/2*d i-C*g i)]
  have h := ginibreAdjacentSum_shift_abs_le e hf hT hC hD x u
  have hDiff : ginibreAdjacentSum e f x-ginibreAdjacentSum e f (x+u) ≤
      C*(∑ i, d i*g i)+a*‖u‖^2 := by
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le h)
  have hSum : C*(∑ i, d i*g i) ≤ (κ/2)*‖u‖^2+(C^2/κ)*(∑ i, (g i)^2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ hYoung i).trans_eq ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    have hd : (∑ i, (d i)^2)=2*‖u‖^2 := sum_ginibreAdjacentCoordinateMap_norm_sq e u
    rw [hd]
    ring
  have hG : (∑ i, (g i)^2) ≤ 2*(Fintype.card (Fin 2 × K):ℝ) *
      ∑ j, min ((x j)^4) ((2*T)^2*(x j)^2) := by
    simp only [g,← pow_mul]
    exact sum_norm_ginibreAdjacentClip_pow_four_le e hT x
  have hA : a*‖u‖^2≤(κ/2)*‖u‖^2 := mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
  have hLast := mul_le_mul_of_nonneg_left hG (by positivity : 0≤ C^2/κ)
  rw [← mul_assoc] at hLast
  linarith only [hDiff,hSum,hA,hLast]

end NHBandPoisson
