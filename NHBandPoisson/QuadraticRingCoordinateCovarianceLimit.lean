module

public import NHBandPoisson.QuadraticRingCoordinateVarianceLimit

/-! The zero-energy Green function also controls off-diagonal
covariances at fixed microscopic separations. -/

@[expose] public noncomputable section

open Filter Function
open scoped BigOperators Topology

namespace NHBandPoisson

def ringIncrementCyclicShift {L : ℕ} [NeZero L] (a : Fin L) (x : RingIncrements L) :
    RingIncrements L :=
  ⟨fun i ↦ x.val (i+a), (Equiv.sum_comp (Equiv.addRight a) x.val).trans x.property⟩

theorem flatScoreLinear_cyclicShift {L : ℕ} [NeZero L] (q : ℝ)
    (a : Fin L) (x : Fin L → ℝ) (i : Fin L) :
    flatScoreLinear q L (fun j ↦ x (j+a)) i = flatScoreLinear q L x (i+a) := by
  rw [flatScoreLinear_apply,flatScoreLinear_apply]
  simp only [finRotate_apply,finRotate_symm_apply]
  congr 3 <;> abel_nf

theorem ringIncrementCyclicShift_represents_zero {L : ℕ} [NeZero L] {q : ℝ}
    (j : Fin L) (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = y.val j)
    (y : RingIncrements L) :
    (∑ i, (ringIncrementCyclicShift j v).val i*flatScoreLinear q L y.val i) = y.val 0 := by
  let b := ringIncrementCyclicShift (-j) y
  have hEq (i : Fin L) :
      (ringIncrementCyclicShift j v).val i*flatScoreLinear q L y.val i =
        v.val (i+j)*flatScoreLinear q L b.val (i+j) := by
    change v.val (i+j)*flatScoreLinear q L y.val i =
      v.val (i+j)*flatScoreLinear q L (fun p ↦ y.val (p+(-j))) (i+j)
    rw [flatScoreLinear_cyclicShift,add_neg_cancel_right]
  simp_rw [hEq]
  rw [show (∑ i, v.val (i+j)*flatScoreLinear q L b.val (i+j)) =
      ∑ i, v.val i*flatScoreLinear q L b.val i from Equiv.sum_comp (Equiv.addRight j) (fun i ↦ v.val i*flatScoreLinear q L b.val i),
    hv b]
  change y.val (j+(-j)) = y.val 0
  rw [add_neg_cancel]

theorem flatScoreOnRing_eq_centeredCoordinateDirection_of_represents
    {L : ℕ} (q : ℝ) (j : Fin L) (v : RingIncrements L)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = y.val j) :
    flatScoreOnRing q L v = centeredCoordinateDirection j := by
  let d := flatScoreOnRing q L v-centeredCoordinateDirection j
  have hd (i : Fin L) : d.val i = flatScoreLinear q L v.val i-
      ((if i=j then 1 else 0)-(L:ℝ)⁻¹) := rfl
  have h := hv d
  rw [flatScoreLinear_symmetric] at h
  have hZ : (∑ i, d.val i*(if i=j then 1 else 0)) = d.val j := by
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hSq : (∑ i, d.val i^2) = 0 := by
    calc
      _ = ∑ i, d.val i*(flatScoreLinear q L v.val i-((if i=j then 1 else 0)-(L:ℝ)⁻¹)) :=
        Finset.sum_congr rfl (fun i _ ↦ by rw [← hd,pow_two])
      _ = 0 := by
        simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
        rw [h,hZ,d.property,zero_mul,sub_zero,sub_self]
  have hD : d = 0 := by
    apply Subtype.ext
    funext i
    have hi := Finset.single_le_sum (f := fun a ↦ d.val a^2) (fun a _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hSq] at hi
    change d.val i = 0
    nlinarith only [hi]
  exact sub_eq_zero.mp hD

theorem sum_abs_flatScoreLinear_zero_sub_le {q : ℝ} (hq : 0 ≤ q)
    {L : ℕ} (v : Fin L → ℝ) :
    (∑ i, |flatScoreLinear 0 L v i-flatScoreLinear q L v i|) ≤
      (2*q/3)*(∑ i, |v i|) := by
  let e := finRotate L
  have h (i : Fin L) :
      flatScoreLinear 0 L v i-flatScoreLinear q L v i =
        (2*q/9)*(v i+v (e.symm i)+v (e i)) := by
    rw [flatScoreLinear_apply,flatScoreLinear_apply]
    unfold e
    ring
  simp_rw [h,abs_mul,abs_of_nonneg (show 0 ≤ 2*q/9 by positivity)]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (2*q/9)*(∑ i, (|v i|+|v (e.symm i)|+|v (e i)|)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Equiv.sum_comp e.symm (fun i ↦ |v i|),
        Equiv.sum_comp e (fun i ↦ |v i|)]
      ring

theorem sum_abs_flatScoreDirection_zero_sub_reference_le {q : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1/2)
    (n : ℕ) (hn : 1 ≤ n) (v : RingIncrements (n+1))
    (hv : ∀ y : RingIncrements (n+1), (∑ i, v.val i*flatScoreLinear q (n+1) y.val i) = y.val 0) :
    (∑ i, |v.val i-(quadraticRingZeroCoordinateDirection n hn).val i|) ≤ 54*q := by
  let w := quadraticRingZeroCoordinateDirection n hn
  let L := n+1
  have hV := flatScoreOnRing_eq_centeredCoordinateDirection_of_represents q 0 v hv
  have hW := flatScoreOnRing_quadraticRingZeroCoordinateDirection n hn
  have hEq : flatScoreOnRing q L v = flatScoreOnRing 0 L w := hV.trans hW.symm
  have hSc (i : Fin L) : flatScoreLinear q L (v.val-w.val) i =
      flatScoreLinear 0 L w.val i-flatScoreLinear q L w.val i := by
    rw [map_sub,Pi.sub_apply]
    rw [show flatScoreLinear q L v.val i = flatScoreLinear 0 L w.val i from congrArg
      (fun p : RingIncrements L ↦ p.val i) hEq]
  have h := mul_sum_abs_le_sum_abs_flatScoreLinear hq (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show q ≤ 1-1/2 by linarith only [hBulk]) (v.val-w.val)
  change (2*(1/2:ℝ)/9)*(∑ i : Fin L, |v.val i-w.val i|) ≤
    ∑ i : Fin L, |flatScoreLinear q L (v.val-w.val) i| at h
  simp_rw [hSc] at h
  have h' := h.trans ((sum_abs_flatScoreLinear_zero_sub_le hq w.val).trans
    (mul_le_mul_of_nonneg_left (sum_abs_quadraticRingZeroCoordinateDirection_le n hn) (by positivity)))
  change (∑ i, |v.val i-w.val i|) ≤ 54*q
  linarith only [h']

theorem tendsto_quadraticRingZeroCoordinateDirection_at_offset {k : ℕ → ℕ}
    (hk : ∀ n, 1 ≤ k n) (hK : Tendsto k atTop atTop)
    (j : ∀ n, Fin (k n+1)) (d : ℕ) (hj : ∀ᶠ n in atTop, (j n).val = d) :
    Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n) (hk n)).val (j n))
      atTop (𝓝 ((3*Real.sqrt 3/2)*quadraticRingZeroGreenRoot^d)) := by
  let r := quadraticRingZeroGreenRoot
  let L (n : ℕ) := k n+1
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hP := tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_quadraticRingZeroGreenRoot_lt_one
  have hR := hP.comp hL
  have hBack := hP.comp ((tendsto_sub_atTop_nat d).comp hL)
  have hNum := hBack.const_add (r^d)
  have hDen := hR.const_sub 1
  rw [add_zero] at hNum
  rw [sub_zero] at hDen
  have hDiv := (hNum.div hDen one_ne_zero).const_mul (9/(2*Real.sqrt 3))
  have hReal : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hCorr := (tendsto_inv_atTop_zero.comp hReal).const_mul (3/2:ℝ)
  rw [mul_zero] at hCorr
  have h := hDiv.sub hCorr
  have hC : 9/(2*Real.sqrt 3) = 3*Real.sqrt 3/2 := by
    apply (div_eq_iff (by positivity : 2*Real.sqrt 3 ≠ 0)).mpr
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [div_one,sub_zero,hC] at h
  apply h.congr'
  filter_upwards [hj] with n hn
  change (3*Real.sqrt 3/2)*((r^d+r^(L n-d))/(1-r^(L n)))-
    (3/2)*(L n:ℝ)⁻¹ = (9/(2*Real.sqrt 3*(1-r^(L n))))*
      (r^(j n).val+r^(L n-(j n).val))-3/(2*(L n:ℝ))
  rw [← hC,hn,← mul_div_assoc,div_mul_eq_mul_div,div_div,div_mul_eq_mul_div]
  ring

theorem tendsto_flatScoreDirection_of_referenceLimit
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1/2)
    (hQ : Tendsto q atTop (𝓝 0)) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (v : ∀ n, RingIncrements (k n+1))
    (hv : ∀ n (y : RingIncrements (k n+1)),
      (∑ i, (v n).val i*flatScoreLinear (q n) (k n+1) y.val i) = y.val 0)
    (j : ∀ n, Fin (k n+1)) {b : ℝ}
    (hRef : Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n) (hk n)).val (j n))
      atTop (𝓝 b)) :
    Tendsto (fun n ↦ (v n).val (j n)) atTop (𝓝 b) := by
  let w (n : ℕ) := quadraticRingZeroCoordinateDirection (k n) (hk n)
  let D (n : ℕ) := (v n).val (j n)-(w n).val (j n)
  have hBound (n : ℕ) : |D n| ≤ 54*q n :=
    (Finset.single_le_sum (f := fun i ↦ |(v n).val i-(w n).val i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ (j n))).trans
      (sum_abs_flatScoreDirection_zero_sub_reference_le (hq n) (hBulk n) (k n) (hk n) (v n) (hv n))
  have hUp := hQ.const_mul (54:ℝ)
  rw [mul_zero] at hUp
  have hDown := hUp.neg
  rw [neg_zero] at hDown
  have hD : Tendsto D atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le hDown hUp
    (fun n ↦ (abs_le.mp (hBound n)).1) (fun n ↦ (abs_le.mp (hBound n)).2)
  have h := hD.add hRef
  rw [zero_add] at h
  exact h.congr fun n ↦ sub_add_cancel _ _

theorem tendsto_flatScoreDirection_at_offset_of_near_origin
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1/2)
    (hQ : Tendsto q atTop (𝓝 0)) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hK : Tendsto k atTop atTop) (v : ∀ n, RingIncrements (k n+1))
    (hv : ∀ n (y : RingIncrements (k n+1)),
      (∑ i, (v n).val i*flatScoreLinear (q n) (k n+1) y.val i) = y.val 0)
    (j : ∀ n, Fin (k n+1)) (d : ℕ) (hj : ∀ᶠ n in atTop, (j n).val = d) :
    Tendsto (fun n ↦ (v n).val (j n))
      atTop (𝓝 ((3*Real.sqrt 3/2)*quadraticRingZeroGreenRoot^d)) :=
  tendsto_flatScoreDirection_of_referenceLimit q hq hBulk hQ k hk v hv j
    (tendsto_quadraticRingZeroCoordinateDirection_at_offset hk hK j d hj)

theorem tendsto_quadraticRingZeroCoordinateDirection_of_long_separation {k : ℕ → ℕ}
    (hk : ∀ n, 1 ≤ k n) (hK : Tendsto k atTop atTop) (j : ∀ n, Fin (k n+1))
    (hNear : Tendsto (fun n ↦ (j n).val) atTop atTop)
    (hFar : Tendsto (fun n ↦ k n+1-(j n).val) atTop atTop) :
    Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n) (hk n)).val (j n))
      atTop (𝓝 0) := by
  let r := quadraticRingZeroGreenRoot
  let L (n : ℕ) := k n+1
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hP := tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_quadraticRingZeroGreenRoot_lt_one
  have hRoot := hP.comp hL
  have hCoef := (hRoot.const_sub 1).const_mul (2*Real.sqrt 3)
  rw [sub_zero,mul_one] at hCoef
  have hC := (tendsto_const_nhds (x := (9:ℝ))).div hCoef (by positivity : 2*Real.sqrt 3 ≠ 0)
  have hSum := (hP.comp hNear).add (hP.comp hFar)
  rw [add_zero] at hSum
  have hMain := hC.mul hSum
  rw [mul_zero] at hMain
  have hReal : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hCorr := (tendsto_inv_atTop_zero.comp hReal).const_mul (3/2:ℝ)
  rw [mul_zero] at hCorr
  have h := hMain.sub hCorr
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  change (9/(2*Real.sqrt 3*(1-r^(L n))))*(r^(j n).val+r^(L n-(j n).val))-
    (3/2)*(L n:ℝ)⁻¹ = (9/(2*Real.sqrt 3*(1-r^(L n))))*
      (r^(j n).val+r^(L n-(j n).val))-3/(2*(L n:ℝ))
  ring

end NHBandPoisson
