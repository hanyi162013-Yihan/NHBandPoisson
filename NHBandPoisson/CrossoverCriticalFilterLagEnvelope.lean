module

public import NHBandPoisson.CrossoverScalarPairLagLimits
public import NHBandPoisson.CrossoverCyclicLagTannery
public import NHBandPoisson.CrossoverCompactCriticalFilterVariance

/-! The critical cyclic inverse filter has uniformly summable lag
covariances, including after shifting by any fixed integer offset. -/

@[expose] public noncomputable section

open Filter
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L

set_option maxHeartbeats 4900000 in
theorem abs_crossoverScalarFilterLagCovariance_geometric
    (w : ℕ→ℝ) {A r : ℝ} (hA : 0≤A) (hr : 0<r) (hr₁ : r<1)
    (hw : ∀ j, |w j|≤A*r^(2*j)) (d : J) :
    |crossoverScalarFilterLagCovariance L w d.val|≤
      (A^2*(1-r)⁻¹)*r^(cyclicBlockDistance d 0) := by
  have hRound : Fin.ofNat L d.val=d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  rw [crossoverScalarFilterLagCovariance_eq_fin_sum, hRound]
  have hDist₀ (i : J) : cyclicBlockDistance 0 i ≤ i.val := by
    have h : (0:J)+(Int.cast (i.val:ℤ))=i := by
      rw [zero_add, Int.cast_natCast]
      exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt])
    simpa only [Int.natAbs_natCast] using cyclicBlockDistance_le_natAbs_of_shift 0 i (i.val:ℤ) h
  have hDist (i : J) : cyclicBlockDistance d 0 ≤ i.val+(i+d).val := by
    have h : cyclicBlockDistance i (i+d)=cyclicBlockDistance 0 d := by
      unfold cyclicBlockDistance
      rw [show i+d-i=d by abel,sub_zero]
    rw [cyclicBlockDistance_comm d 0, ← h]
    exact (cyclicBlockDistance_triangle i 0 (i+d)).trans
      (Nat.add_le_add (by rw [cyclicBlockDistance_comm]; exact hDist₀ i) (hDist₀ (i+d)))
  have hSum : (∑ i : J, r^i.val)≤(1-r)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range,← tsum_geometric_of_lt_one hr.le hr₁]
    exact (summable_geometric_of_lt_one hr.le hr₁).sum_le_tsum _ fun j _ ↦ pow_nonneg hr.le j
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : J, (A^2*r^(cyclicBlockDistance d 0))*r^i.val := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      refine (mul_le_mul (hw i.val) (hw (i+d).val) (abs_nonneg _) (by positivity)).trans ?_
      have ht : cyclicBlockDistance d 0+i.val≤2*i.val+2*(i+d).val := by have := hDist i; omega
      calc
        _ = A^2*r^(2*i.val+2*(i+d).val) := by rw [pow_add]; ring
        _ ≤ A^2*r^(cyclicBlockDistance d 0+i.val) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁.le ht) (sq_nonneg _)
        _ = _ := by rw [pow_add,mul_assoc]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring)

theorem abs_crossoverScalarFilterLagCovariance_shift_geometric
    (w : ℕ→ℝ) {C r : ℝ} (hC : 0≤C) (hr : 0<r) (hr₁ : r<1)
    (h : ∀ j : J,|crossoverScalarFilterLagCovariance L w j.val|≤C*r^(cyclicBlockDistance j 0))
    (d : ℤ) (j : J) :
    |crossoverScalarFilterLagCovariance L w ((Int.cast d:J)-j).val|≤
      (C*r⁻¹^d.natAbs)*r^(cyclicBlockDistance j 0) := by
  let i : J := Int.cast d
  have hI : cyclicBlockDistance i 0≤d.natAbs := by
    rw [cyclicBlockDistance_comm]
    exact cyclicBlockDistance_le_natAbs_of_shift 0 i d (zero_add _)
  have he : cyclicBlockDistance j i=cyclicBlockDistance (i-j) 0 := by
    rw [cyclicBlockDistance_comm (i-j) 0]
    unfold cyclicBlockDistance
    rw [sub_zero]
  have hDist := (cyclicBlockDistance_triangle j i 0).trans (Nat.add_le_add (le_of_eq he) hI)
  have hPow : r^(cyclicBlockDistance (i-j) 0)≤(r^d.natAbs)⁻¹*r^(cyclicBlockDistance j 0) := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (pow_pos hr _)).2
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr₁.le hDist
  change |crossoverScalarFilterLagCovariance L w (i-j).val|≤
    (C*r⁻¹^d.natAbs)*r^(cyclicBlockDistance j 0)
  refine (h (i-j)).trans ?_
  exact (mul_le_mul_of_nonneg_left hPow hC).trans_eq (by rw [inv_pow,mul_assoc])

theorem abs_crossoverScalarCriticalAR_lag_geometric (d : J) :
    |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight 0 L) d.val|≤
      180*(4/5:ℝ)^(cyclicBlockDistance d 0) := by
  have h := abs_crossoverScalarFilterLagCovariance_geometric (crossoverScalarARWeight 0 L)
    (A:=6) (r:=4/5) (by norm_num) (by norm_num) (by norm_num) (fun j ↦ by
      have h := abs_crossoverScalarARWeight_le (q:=0) (δ:=1) le_rfl (by norm_num) le_rfl
        (by norm_num) (NeZero.pos L) j
      have h₀ : |crossoverScalarARWeight 0 L j|≤6*(1/2:ℝ)^j := by norm_num at h ⊢; exact h
      rw [pow_mul]
      exact h₀.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))) d
  convert h using 1
  norm_num

theorem abs_crossoverScalarCriticalAR_lag_shift_geometric (d : ℤ) (j : J) :
    |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight 0 L) ((Int.cast d:J)-j).val|≤
      (180*(4/5:ℝ)⁻¹^d.natAbs)*(4/5:ℝ)^(cyclicBlockDistance j 0) :=
  abs_crossoverScalarFilterLagCovariance_shift_geometric _ (by norm_num) (by norm_num) (by norm_num)
    abs_crossoverScalarCriticalAR_lag_geometric d j

theorem abs_crossoverScalarAR_lag_geometric {q δ : ℝ} (hq : 0≤q) (hδ : 0<δ)
    (hδ₁ : δ≤1) (hBulk : q≤1-δ) (d : J) :
    let r := 1-δ/4
    |crossoverScalarFilterLagCovariance L (crossoverScalarARWeight q L) d.val|≤
      ((6/δ)^2*(1-r)⁻¹)*r^(cyclicBlockDistance d 0) := by
  intro r
  apply abs_crossoverScalarFilterLagCovariance_geometric _ (by positivity)
    (show 0<1-δ/4 by linarith) (show 1-δ/4<1 by linarith) _ d
  intro j
  rw [pow_mul]
  exact (abs_crossoverScalarARWeight_le hq hδ hδ₁ hBulk (NeZero.pos L) j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (show 1-δ/2≤r^2 by
      unfold r; nlinarith only [sq_nonneg δ]) _) (by positivity))

theorem tendsto_crossoverScalarCriticalAR_lag_shift
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (d j : ℤ) :
    Tendsto (fun n ↦ crossoverScalarFilterLagCovariance (l n+1) (crossoverScalarARWeight 0 (l n+1))
      ((Int.cast d:Fin (l n+1))-Int.cast j).val) atTop
      (𝓝 ((Real.sqrt 3-2)^(d-j).natAbs*(3*Real.sqrt 3/2))) := by
  have h := tendsto_crossoverScalarAR_lag_covariance (δ:=1) (q₀:=0) (by norm_num)
    le_rfl le_rfl (by norm_num) (fun _ ↦ 0) tendsto_const_nhds (by simp) l hl (d-j).natAbs
  simpa only [crossoverScalarARParameter_critical, crossoverScalarInfiniteVariance_critical,
    ← Int.cast_sub, crossoverScalarFilterLagCovariance_intCast] using h

end NHBandPoisson
