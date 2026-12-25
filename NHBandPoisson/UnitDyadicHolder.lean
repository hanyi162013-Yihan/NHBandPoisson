module

public import NHBandPoisson.UnitDyadicPathCompact
public import Mathlib.Topology.MetricSpace.Holder

/-! Geometric bounds on the dyadic increments give a Hölder bound
on the whole interval with the corresponding exponent. -/

@[expose] public noncomputable section

open Filter Metric Set
open scoped NNReal ENNReal Topology

namespace NHBandPoisson

theorem dist_unitInterval_le_one (s t : unitInterval) : dist s t ≤ 1 := by
  change |(s:ℝ)-(t:ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [s.2.1,t.2.2], by linarith [s.2.2,t.2.1]⟩

theorem exists_dyadicMesh_between {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ m : ℕ, d ≤ ((2:ℝ)^m)⁻¹ ∧ ((2:ℝ)^m)⁻¹ < 2*d := by
  have hT : Tendsto (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have h : ∃ n : ℕ, ((2:ℝ)^n)⁻¹ < d := (hT.eventually (Iio_mem_nhds hd)).exists
  have hN := Nat.find_spec h
  cases hm : Nat.find h with
  | zero =>
    rw [hm,pow_zero,inv_one] at hN
    exact (not_lt_of_ge hd' hN).elim
  | succ m =>
    refine ⟨m,le_of_not_gt (Nat.find_min h (by omega)),?_⟩
    rw [hm,pow_succ,mul_inv] at hN
    linarith only [hN]

theorem holderWith_of_dyadic_dist_le {β C : ℝ≥0} (hβ : 0 < β)
    {f : C(unitInterval, ℝ)}
    (hInc : ∀ m : ℕ, ∀ i : Fin (2^m),
      dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ)) ≤
        C*((2:ℝ)⁻¹^(β:ℝ))^m) :
    let q := (2:ℝ)⁻¹^(β:ℝ)
    HolderWith (((C:ℝ)*(1+2/(1-q))*(2:ℝ)^(β:ℝ)).toNNReal) β f := by
  intro q
  let g (t : unitInterval) := f t-f 0
  let G : C(unitInterval, ℝ) := ⟨g, f.continuous.sub continuous_const⟩
  have hβ' : 0 < (β:ℝ) := NNReal.coe_pos.mpr hβ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ'
  have hShift (s t : unitInterval) : dist (G s) (G t) = dist (f s) (f t) := by
    change |f s-f 0-(f t-f 0)| = |f s-f t|
    congr 1
    ring
  have hMem : G ∈ unitDyadicPathSet q C := by
    refine ⟨sub_self _,fun m i ↦ ?_⟩
    rw [hShift]
    exact hInc m i
  let B := (C:ℝ)*(1+2/(1-q))*(2:ℝ)^(β:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity [sub_pos.mpr hq']
  have hBound (s t : unitInterval) : dist (f s) (f t) ≤ B*dist s t^(β:ℝ) := by
    by_cases he : s = t
    · subst t
      rw [dist_self,dist_self]
      positivity
    obtain ⟨m,hLo,hHi⟩ := exists_dyadicMesh_between (dist_pos.mpr he) (dist_unitInterval_le_one s t)
    have h := dist_le_of_mem_unitDyadicPathSet hq hq' C.coe_nonneg hMem m hLo
    rw [hShift] at h
    have hQ : q^m = (((2:ℝ)^m)⁻¹)^(β:ℝ) := by
      dsimp [q]
      rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)⁻¹),
        ← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)⁻¹), mul_comm (m:ℝ)]
    rw [hQ] at h
    refine h.trans ?_
    have hm := Real.rpow_le_rpow (by positivity) hHi.le hβ'.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg] at hm
    unfold B
    calc
      _ = (C*(1+2/(1-q)))*(((2:ℝ)^m)⁻¹)^(β:ℝ) := by ring
      _ ≤ (C*(1+2/(1-q)))*((2:ℝ)^(β:ℝ)*dist s t^(β:ℝ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity [sub_pos.mpr hq'])
      _ = _ := by ring
  intro s t
  change edist (f s) (f t) ≤ (B.toNNReal:ℝ≥0∞)*edist s t^(β:ℝ)
  rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg]
  change ENNReal.ofReal (dist (f s) (f t)) ≤ ENNReal.ofReal B * ENNReal.ofReal (dist s t^(β:ℝ))
  rw [← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal (hBound s t)

end NHBandPoisson
