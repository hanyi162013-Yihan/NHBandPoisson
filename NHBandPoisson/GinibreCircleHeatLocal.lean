module

public import NHBandPoisson.GinibreCircleHeatDensity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! On a fixed interval around zero, the nonzero lifts in the
wrapped Gaussian density have a geometrically summable bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem ginibreCircle_shift_square_bound {T x : ℝ} (hT : 0<T)
    (hx : |x| ≤ T/4) (n : ℤ) :
    x^2+((n.natAbs:ℕ):ℝ)*T^2/2 ≤ (x+(n:ℝ)*T)^2 := by
  by_cases hn : n=0
  · subst n
    simp
  let N := (n.natAbs:ℝ)
  have hNA : |(n:ℝ)|=N := by
    rw [← Int.cast_abs]
    exact (Nat.cast_natAbs (α:=ℝ) n).symm
  have hN : 0≤N := by positivity
  have hN₁ : 1≤N := by
    unfold N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn))
  have hnSq : (n:ℝ)^2=N^2 := by rw [← hNA,sq_abs]
  have hCross : |2*x*((n:ℝ)*T)| ≤ N*T^2/2 := by
    rw [abs_mul,abs_mul (2:ℝ) x,abs_mul (n:ℝ) T,abs_of_nonneg hT.le,hNA,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*(T/4)*(N*T) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (by norm_num)) (mul_nonneg hN hT.le)
      _ = _ := by ring
  have hLo : -(N*T^2/2) ≤ 2*x*((n:ℝ)*T) :=
    (neg_le_neg hCross).trans (neg_abs_le _)
  have hQ : N*T^2 ≤ N^2*T^2 := mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg hN (sub_nonneg.mpr hN₁)]) (sq_nonneg T)
  change x^2+N*T^2/2 ≤ (x+(n:ℝ)*T)^2
  calc
    _ ≤ x^2+2*x*((n:ℝ)*T)+N^2*T^2 := by linarith only [hLo,hQ]
    _ = _ := by rw [← hnSq]; ring

private theorem ginibreCircle_gaussianPDF_shift_le {T x : ℝ} (hT : 0<T) (hx : |x| ≤ T/4)
    (t : ℝ≥0) (ht : 0<t) (n : ℤ) :
    gaussianPDF 0 t (x+n•T) ≤ gaussianPDF 0 t x*
      (ENNReal.ofReal (Real.exp (-T^2/(4*(t:ℝ)))))^n.natAbs := by
  let r := Real.exp (-T^2/(4*(t:ℝ)))
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast ht
  have he : -((x+(n:ℝ)*T)^2)/(2*(t:ℝ)) ≤
      -(x^2)/(2*(t:ℝ))+(n.natAbs:ℝ)*(-T^2/(4*(t:ℝ))) := by
    have h := div_le_div_of_nonneg_right
      (neg_le_neg (ginibreCircle_shift_square_bound hT hx n)) (by positivity : 0 ≤ 2*(t:ℝ))
    refine h.trans_eq ?_
    ring
  rw [zsmul_eq_mul,gaussianPDF,gaussianPDF,← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal_def,sub_zero]
  let c := (Real.sqrt (2*Real.pi*(t:ℝ)))⁻¹
  change c*Real.exp (-((x+(n:ℝ)*T)^2)/(2*(t:ℝ))) ≤
    (c*Real.exp (-(x^2)/(2*(t:ℝ))))*r^n.natAbs
  unfold r
  rw [mul_assoc c,← Real.exp_nat_mul,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by unfold c; positivity)

theorem tsum_ginibreCircle_int_geom (r : ℝ≥0∞) :
    (∑' n : ℤ, r^n.natAbs) = (1-r)⁻¹ + r*(1-r)⁻¹ := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq (fun n : ℤ ↦ r^n.natAbs)]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' n : ℕ, r^n)+(∑' n : ℕ, r^(n+1)) = _
  rw [ENNReal.tsum_geometric,ENNReal.tsum_geometric_add_one]

theorem ginibreCircleHeatDensity_local_bounds {T : ℝ} [Fact (0<T)] {x : ℝ}
    (hx : |x| ≤ T/4) (t : ℝ≥0) (ht : 0<t) :
    let r := ENNReal.ofReal (Real.exp (-T^2/(4*(t:ℝ))))
    let f := gaussianPDF 0 t
    f x ≤ ginibreCircleProjectedDensity f (x : AddCircle T) ∧
      ginibreCircleProjectedDensity f (x : AddCircle T) ≤ f x*((1-r)⁻¹+r*(1-r)⁻¹) := by
  intro r f
  have hT : 0<T := Fact.out
  rw [ginibreCircleProjectedDensity_coe,ginibreCirclePeriodization_eq_int_sum hT.ne']
  constructor
  · simpa only [zero_zsmul,add_zero] using (ENNReal.le_tsum (f:=fun n : ℤ ↦ f (x+n•T)) 0)
  · calc
      _ ≤ ∑' n : ℤ, f x*r^n.natAbs := ENNReal.tsum_le_tsum fun n ↦
        ginibreCircle_gaussianPDF_shift_le hT hx t ht n
      _ = _ := by rw [ENNReal.tsum_mul_left,tsum_ginibreCircle_int_geom]

end NHBandPoisson
