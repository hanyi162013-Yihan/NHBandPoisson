module

public import NHBandPoisson.CriticalRingMassIncrementBound
public import NHBandPoisson.UnitDyadicHolder
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! All sub-half Hölder exponents hold for critical mass profiles.
The high increment moments make the exceptional dyadic levels summable. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal Topology

namespace NHBandPoisson

private theorem dyadicHolder_level_factor (M q : ℝ) (m p : ℕ) :
    (2:ℝ)^m*(M*(Real.sqrt (((2:ℝ)^m)⁻¹))^p/(q^m)^p) =
      M*(2/(Real.sqrt 2*q)^p)^m := by
  have hs : Real.sqrt ((2:ℝ)^m) = (Real.sqrt 2)^m := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (m:ℝ)]
  have hMul : (Real.sqrt 2^m)^p * (q^m)^p = ((Real.sqrt 2*q)^p)^m := by
    rw [← mul_pow,← mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [Real.sqrt_inv,hs,inv_pow,div_pow,← hMul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem ae_exists_holderWith_of_reference_comparison
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    {β : ℝ≥0} (hβ : 0 < β) (hβ' : β < 1/2) :
    ∀ᵐ f : C(unitInterval, ℝ) ∂(R : Measure C(unitInterval, ℝ)), ∃ K : ℝ≥0, HolderWith K β f := by
  let X := C(unitInterval, ℝ)
  let μ := (R : Measure X)
  let q := (2:ℝ)⁻¹^(β:ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hβR : (β:ℝ) < 1/2 := by exact_mod_cast hβ'
  have hS : 1 < Real.sqrt 2*q := by
    unfold q
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg_one,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.one_lt_rpow (by norm_num)
    linarith only [hβR]
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hS).eventually_gt_atTop (2:ℝ)).exists
  obtain ⟨M,hM,hMom⟩ := exists_uniform_integral_abs_massIncrement_pow_le_of_reference_comparison
    p ha hC R hComp
  let r := 2/(Real.sqrt 2*q)^p
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < (Real.sqrt 2*q)^p)).mpr hp
  let d (m : ℕ) (i : Fin (2^m)) (f : X) :=
    dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ))
  let E (m : ℕ) (i : Fin (2^m)) := {f : X | q^m < d m i f}
  have hEdge (m : ℕ) (i : Fin (2^m)) : μ.real (E m i) ≤
      M*(Real.sqrt (((2:ℝ)^m)⁻¹))^p/(q^m)^p := by
    have hD := hMom (unitDyadicGrid m i.castSucc) (unitDyadicGrid m i.succ)
    rw [dist_comm (unitDyadicGrid m i.castSucc),dist_unitDyadicGrid_adjacent] at hD
    have hD' : Integrable (fun f ↦ (d m i f)^p) μ ∧
        (∫ f, (d m i f)^p ∂μ) ≤ M*(Real.sqrt (((2:ℝ)^m)⁻¹))^p := by
      simpa only [d,Real.dist_eq] using hD
    have hMark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun f ↦ pow_nonneg (dist_nonneg : 0 ≤ d m i f) p) hD'.1 ((q^m)^p)
    apply (le_div_iff₀ (by positivity : 0 < (q^m)^p)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun f hf ↦
      pow_le_pow_left₀ (pow_nonneg hq.le m) (le_of_lt (show q^m < d m i f from hf)) p))
        (by positivity)).trans (hMark.trans hD'.2)
  have hLevel (m : ℕ) : μ (⋃ i, E m i) ≤ ENNReal.ofReal (M*r^m) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_iUnion_fintype_le (E m)).trans ?_
    calc
      _ ≤ ∑ _ : Fin (2^m), M*(Real.sqrt (((2:ℝ)^m)⁻¹))^p/(q^m)^p :=
        Finset.sum_le_sum fun i _ ↦ hEdge m i
      _ = (2:ℝ)^m*(M*(Real.sqrt (((2:ℝ)^m)⁻¹))^p/(q^m)^p) := by simp
      _ = _ := dyadicHolder_level_factor M q m p
  have hSums : (∑' m, μ (⋃ i, E m i)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hLevel)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one hr hr').mul_left M)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hSums] with f hf
  obtain ⟨n,hn⟩ := eventually_atTop.mp hf
  let K := 1+∑ m ∈ Finset.range n, ∑ i : Fin (2^m), d m i f/(q^m)
  have hK₁ : 1 ≤ K := by
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg dist_nonneg (pow_nonneg hq.le k)
  have hK : 0 ≤ K := zero_le_one.trans hK₁
  have hKm : ∀ m : ℕ, ∀ i : Fin (2^m), d m i f ≤ K*(q^m) := by
    intro m i
    by_cases hm : m < n
    · apply (div_le_iff₀ (pow_pos hq m)).mp
      calc
        _ ≤ ∑ j : Fin (2^m), d m j f/(q^m) :=
          Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ i)
        _ ≤ ∑ k ∈ Finset.range n, ∑ j : Fin (2^k), d k j f/(q^k) :=
          Finset.single_le_sum (f := fun k ↦ ∑ j : Fin (2^k), d k j f/(q^k))
            (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg dist_nonneg (pow_nonneg hq.le k))
            (Finset.mem_range.mpr hm)
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
    · have h := hn m (le_of_not_gt hm)
      have hd : d m i f ≤ q^m := le_of_not_gt fun hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩)
      exact hd.trans (le_mul_of_one_le_left (pow_nonneg hq.le _) hK₁)
  exact ⟨_,holderWith_of_dyadic_dist_le (C := ⟨K,hK⟩) hβ hKm⟩

end NHBandPoisson
