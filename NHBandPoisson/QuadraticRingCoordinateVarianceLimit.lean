module

public import NHBandPoisson.QuadraticRingZeroCoordinateVariance

/-! The variance of one scaled ring increment approaches the diagonal
Green function on the infinite line as the spectral energy vanishes. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem sum_abs_quadraticRingZeroCoordinateDirection_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ i, |(quadraticRingZeroCoordinateDirection n hn).val i|) ≤ 9 := by
  let v := quadraticRingZeroCoordinateDirection n hn
  have hA (i : Fin (n+1)) : flatScoreLinear 0 (n+1) v.val i =
      (centeredCoordinateDirection (0:Fin (n+1))).val i :=
    congrArg (fun p : RingIncrements (n+1) ↦ p.val i)
      (flatScoreOnRing_quadraticRingZeroCoordinateDirection n hn)
  have h := mul_sum_abs_le_sum_abs_flatScoreLinear (q := 0) (δ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) v.val
  simp only [hA] at h
  have h' := h.trans (centeredCoordinateDirection_sum_abs_le (0:Fin (n+1)))
  linarith only [h']

theorem abs_flatScoreLinear_zero_sub_le {q B : ℝ} (hq : 0 ≤ q)
    {L : ℕ} (v : Fin L → ℝ) (hB : ∀ i, |v i| ≤ B) (i : Fin L) :
    |flatScoreLinear 0 L v i-flatScoreLinear q L v i| ≤ 2*q*B/3 := by
  let p := (finRotate L).symm i
  let s := finRotate L i
  have hEq : flatScoreLinear 0 L v i-flatScoreLinear q L v i =
      (2*q/9)*(v i+v p+v s) := by
    rw [flatScoreLinear_apply,flatScoreLinear_apply]
    unfold p s
    ring
  rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*q/9)]
  have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hB i) (hB p))) (hB s))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*q/9)).trans_eq (by ring)

theorem abs_flatScoreDirection_zero_sub_reference_le {q : ℝ} (hq : 0 ≤ q)
    (n : ℕ) (hn : 1 ≤ n) (v : RingIncrements (n+1))
    (hv : ∀ y : RingIncrements (n+1), (∑ i, v.val i*flatScoreLinear q (n+1) y.val i) = y.val 0)
    (hV : (∑ i, |v.val i|) ≤ 18) :
    |v.val 0-(quadraticRingZeroCoordinateDirection n hn).val 0| ≤ 108*q := by
  let L := n+1
  let w := quadraticRingZeroCoordinateDirection n hn
  have hW (i : Fin L) : |w.val i| ≤ 9 :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (w.val j)) (Finset.mem_univ i)).trans
      (sum_abs_quadraticRingZeroCoordinateDirection_le n hn)
  have hDiff :
      v.val 0-w.val 0 =
        ∑ i, v.val i*(flatScoreLinear 0 L w.val i-flatScoreLinear q L w.val i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change _ = (∑ i, v.val i*flatScoreLinear 0 L w.val i)-_
    have h := quadraticRingZeroCoordinateDirection_represents n hn v
    rw [flatScoreLinear_symmetric] at h
    rw [show (∑ i, v.val i*flatScoreLinear 0 L w.val i) = v.val 0 from h,
      show (∑ i, v.val i*flatScoreLinear q L w.val i) = w.val 0 from hv w]
  change |v.val 0-w.val 0| ≤ _
  rw [hDiff]
  calc
    _ ≤ ∑ i, |v.val i*(flatScoreLinear 0 L w.val i-flatScoreLinear q L w.val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v.val i| * (6*q) := by
      simp_rw [abs_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_flatScoreLinear_zero_sub_le hq w.val hW i).trans_eq (by ring)
    _ ≤ 108*q := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hV (by positivity)).trans_eq (by ring)

theorem tendsto_quadraticRingZeroCoordinateDirection_zero {k : ℕ → ℕ}
    (hk : ∀ n, 1 ≤ k n) (hK : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n) (hk n)).val 0)
      atTop (𝓝 (3*Real.sqrt 3/2)) := by
  let r := quadraticRingZeroGreenRoot
  have hK' := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hR : Tendsto (fun n ↦ r^(k n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_quadraticRingZeroGreenRoot_lt_one).comp hK'
  have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hUp := (hOne.add hR).const_mul (9/(2*Real.sqrt 3))
  have hDown := hOne.sub hR
  rw [sub_zero] at hDown
  have hDiv := hUp.div hDown one_ne_zero
  have hL : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK'
  have hCorr := (tendsto_inv_atTop_zero.comp hL).const_mul (3/2:ℝ)
  rw [mul_zero] at hCorr
  have h := hDiv.sub hCorr
  have hVal : 9/(2*Real.sqrt 3)*(1+0)/1-0 = 3*Real.sqrt 3/2 := by
    simp only [add_zero,mul_one,div_one,sub_zero]
    apply (div_eq_iff (by positivity : 2*Real.sqrt 3 ≠ 0)).mpr
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hVal] at h
  refine h.congr fun n ↦ ?_
  rw [quadraticRingZeroCoordinateDirection_zero]
  change 9/(2*Real.sqrt 3)*(1+r^(k n+1))/(1-r^(k n+1))-(3/2)*((k n+1:ℕ):ℝ)⁻¹ = _
  ring

theorem tendsto_flatScoreDirection_zero_of_near_origin
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hQ : Tendsto q atTop (𝓝 0))
    (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) (hK : Tendsto k atTop atTop)
    (v : ∀ n, RingIncrements (k n+1))
    (hV : ∀ n, (∑ i, |(v n).val i|) ≤ 18)
    (hv : ∀ n (y : RingIncrements (k n+1)),
      (∑ i, (v n).val i*flatScoreLinear (q n) (k n+1) y.val i) = y.val 0) :
    Tendsto (fun n ↦ (v n).val 0) atTop (𝓝 (3*Real.sqrt 3/2)) := by
  let d (n : ℕ) := (v n).val 0-(quadraticRingZeroCoordinateDirection (k n) (hk n)).val 0
  have hBound (n : ℕ) : |d n| ≤ 108*q n :=
    abs_flatScoreDirection_zero_sub_reference_le (hq n) (k n) (hk n) (v n) (hv n) (hV n)
  have hUp := hQ.const_mul (108:ℝ)
  rw [mul_zero] at hUp
  have hDown := hUp.neg
  rw [neg_zero] at hDown
  have hd : Tendsto d atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le hDown hUp
    (fun n ↦ (abs_le.mp (hBound n)).1) (fun n ↦ (abs_le.mp (hBound n)).2)
  have h := hd.add (tendsto_quadraticRingZeroCoordinateDirection_zero hk hK)
  rw [zero_add] at h
  exact h.congr fun n ↦ by dsimp [d]; ring

end NHBandPoisson
