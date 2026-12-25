module

public import NHBandPoisson.UnitDyadicPathCompact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Fourth moments bounded by the square of the time increment give
uniformly tight laws of continuous paths starting at zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem dyadic_path_level_factor (B C q : ℝ) (hC : 0 < C) (hq : 0 < q) (m : ℕ) :
    (2:ℝ)^m*(B*(((2:ℝ)^m)⁻¹)^2/(C*q^m)^4) = (B/C^4)*((2*q^4)⁻¹)^m := by
  calc
    _ = (B/C^4)*(1/((2:ℝ)^m*(q^m)^4)) := by
      field_simp
    _ = _ := by
      rw [show (q^m)^4 = (q^4)^m by rw [← pow_mul,Nat.mul_comm m 4,pow_mul],
        ← mul_pow,one_div,inv_pow]

set_option maxHeartbeats 4000000 in
theorem measure_unitDyadicPathSet_compl_le {P : ProbabilityMeasure C(unitInterval, ℝ)}
    (hZero : ∀ᵐ f ∂(P:Measure C(unitInterval, ℝ)), f 0 = 0)
    {B C q : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hq : 0 < q) (hq' : 1 < 2*q^4)
    (hStep : ∀ s t : unitInterval,
      Integrable (fun f ↦ dist (f s) (f t)^4) (P:Measure C(unitInterval, ℝ)) ∧
      (∫ f, dist (f s) (f t)^4 ∂(P:Measure C(unitInterval, ℝ))) ≤ B*dist s t ^2) :
    (P:Measure C(unitInterval, ℝ)) (unitDyadicPathSet q C)ᶜ ≤
      ENNReal.ofReal ((B/C^4)/(1-(2*q^4)⁻¹)) := by
  let μ := (P:Measure C(unitInterval, ℝ))
  let d (m : ℕ) (i : Fin (2^m)) (f : C(unitInterval, ℝ)) :=
    dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ))
  let E (m : ℕ) (i : Fin (2^m)) := {f | C*q^m < d m i f}
  let r := (2*q^4)⁻¹
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hq'
  have hBad : (unitDyadicPathSet q C)ᶜ ≤ᵐ[μ] ⋃ m, ⋃ i, E m i := by
    filter_upwards [hZero] with f hf
    intro h
    change ¬(f 0 = 0 ∧ ∀ m i, d m i f ≤ C*q^m) at h
    simp only [hf,true_and,not_forall,not_le] at h
    rcases h with ⟨m,i,hi⟩
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨i,hi⟩⟩
  have hEdge (m : ℕ) (i : Fin (2^m)) : μ.real (E m i) ≤
      B*(((2:ℝ)^m)⁻¹)^2/(C*q^m)^4 := by
    have hc : 0 < C*q^m := by positivity
    have hD₀ : 0 ≤ᵐ[μ] (fun f ↦ (d m i f)^4) := ae_of_all _ fun _ ↦ by positivity
    have hD := hStep (unitDyadicGrid m i.castSucc) (unitDyadicGrid m i.succ)
    have hMark := mul_meas_ge_le_integral_of_nonneg hD₀ hD.1 ((C*q^m)^4)
    apply (le_div_iff₀ (by positivity)).mpr
    have hSub : E m i ⊆ {f | (C*q^m)^4 ≤ (d m i f)^4} := fun _ hf ↦
      pow_le_pow_left₀ hc.le (le_of_lt hf) 4
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (by positivity)).trans
      (hMark.trans ?_)
    rw [dist_comm,dist_unitDyadicGrid_adjacent] at hD
    exact hD.2
  have hLevel (m : ℕ) : μ.real (⋃ i, E m i) ≤ (B/C^4)*r^m := by
    refine (measureReal_iUnion_fintype_le (E m)).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2^m), B*(((2:ℝ)^m)⁻¹)^2/(C*q^m)^4 := Finset.sum_le_sum (fun i _ ↦ hEdge m i)
      _ = (2:ℝ)^m*(B*(((2:ℝ)^m)⁻¹)^2/(C*q^m)^4) := by simp
      _ = _ := dyadic_path_level_factor B C q hC hq m
  have hOfReal (m : ℕ) : μ (⋃ i, E m i) ≤ ENNReal.ofReal ((B/C^4)*r^m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hLevel m)
  calc
    _ ≤ μ (⋃ m, ⋃ i, E m i) := measure_mono_ae hBad
    _ ≤ ∑' m, μ (⋃ i, E m i) := measure_iUnion_le _
    _ ≤ ∑' m, ENNReal.ofReal ((B/C^4)*r^m) := ENNReal.tsum_le_tsum hOfReal
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_geometric_of_lt_one hr₀ hr).mul_left (B/C^4)),
        tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr]
      simp only [div_eq_mul_inv,r]

theorem isTightMeasureSet_range_of_fourth_bound {J : Type*}
    (P : J → ProbabilityMeasure C(unitInterval, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hZero : ∀ n, ∀ᵐ f ∂(P n:Measure C(unitInterval, ℝ)), f 0 = 0)
    (hStep : ∀ n (s t : unitInterval),
      Integrable (fun f ↦ dist (f s) (f t)^4) (P n:Measure C(unitInterval, ℝ)) ∧
      (∫ f, dist (f s) (f t)^4 ∂(P n:Measure C(unitInterval, ℝ))) ≤ B*dist s t ^2) :
    IsTightMeasureSet (range fun n ↦ (P n:Measure C(unitInterval, ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ ↦ hεtop ▸ le_top⟩
  let q : ℝ := 9/10
  have hq : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  have hq₄ : 1 < 2*q^4 := by norm_num [q]
  let r := (2*q^4)⁻¹
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hq₄
  let A := B/(1-r)
  have hA : 0 ≤ A := div_nonneg hB (sub_nonneg.mpr hr.le)
  have hE : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  let C := 1+A/ε.toReal
  have hC₁ : 1 ≤ C := by unfold C; linarith [div_nonneg hA hE.le]
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hUB : (B/C^4)/(1-r) ≤ ε.toReal := by
    rw [div_right_comm]
    apply (div_le_iff₀ (by positivity)).mpr
    have h : A/ε.toReal ≤ C := by unfold C; linarith
    have h' : C ≤ C^4 := by
      rw [show C^4 = C*C^3 by ring]
      exact le_mul_of_one_le_right hC.le (one_le_pow₀ hC₁)
    exact (div_le_iff₀ hE).mp (h.trans h') |>.trans_eq (mul_comm _ _)
  refine ⟨unitDyadicPathSet q C,isCompact_unitDyadicPathSet hq.le hq₁ hC.le,?_⟩
  rintro _ ⟨n,rfl⟩
  refine (measure_unitDyadicPathSet_compl_le (hZero n) hB hC hq hq₄ (hStep n)).trans ?_
  rw [← ENNReal.ofReal_toReal hεtop]
  exact ENNReal.ofReal_le_ofReal hUB

end NHBandPoisson
