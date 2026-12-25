module

public import NHBandPoisson.CrossoverArcSimpleRootSum

/-! Finite complex-weighted simple-root sums are measurable. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem toReal_sum_ofReal_real {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i,0≤f i) :
    (∑ i,ENNReal.ofReal (f i)).toReal=∑ i,f i := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hf i),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ ↦ hf i))]

private theorem tsum_real_eq_positive_sub_negative {ι : Type*} [Finite ι] (f : ι → ℝ) :
    (∑' i,f i)=(∑' i,ENNReal.ofReal (f i)).toReal-(∑' i,ENNReal.ofReal (-f i)).toReal := by
  let : Fintype ι := Fintype.ofFinite ι
  have hSum (g : ι → ℝ) : (∑ i,ENNReal.ofReal (g i)).toReal=∑ i,max (g i) 0 := by
    have he (i : ι) : ENNReal.ofReal (g i)=ENNReal.ofReal (max (g i) 0) := by
      rcases le_total (g i) 0 with h | h
      · rw [max_eq_right h,ENNReal.ofReal_eq_zero.mpr h,ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    simp_rw [he]
    exact toReal_sum_ofReal_real _ (fun _ ↦ le_max_right _ _)
  simp only [tsum_fintype,hSum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (f i) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem measurable_crossoverArcSimpleRootComplexSum {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    (p : P→ℂ[X]) (hp : ∀ z : ℂ × P,AnalyticAt ℂ (fun x : ℂ × P ↦ (p x.2).eval x.1) z)
    (g : ℂ × P→ℂ) (hg : Measurable g) :
    Measurable (fun a ↦ ∑' u : crossoverArcSimpleRoots (p a),g (u,a)) := by
  have hPart (b : ℂ × P → ℝ) (hb : Measurable b) :
      Measurable (fun a ↦ ∑' u : crossoverArcSimpleRoots (p a),b (u,a)) := by
    have hPositive := measurable_crossoverArcSimpleRootSum p hp _ hb.ennreal_ofReal
    have hNegative := measurable_crossoverArcSimpleRootSum p hp _ hb.neg.ennreal_ofReal
    have hEq (a : P) := @tsum_real_eq_positive_sub_negative (crossoverArcSimpleRoots (p a))
      (finite_crossoverArcSimpleRoots (p a)).to_subtype (fun u ↦ b (u,a))
    simp_rw [hEq]
    exact hPositive.ennreal_toReal.sub hNegative.ennreal_toReal
  have hRe := hPart (fun x ↦ (g x).re) (Complex.continuous_re.measurable.comp hg)
  have hIm := hPart (fun x ↦ (g x).im) (Complex.continuous_im.measurable.comp hg)
  have hC : Measurable (fun a ↦
      Complex.ofReal (∑' u : crossoverArcSimpleRoots (p a),(g (u,a)).re)+
        Complex.ofReal (∑' u : crossoverArcSimpleRoots (p a),(g (u,a)).im)*Complex.I) :=
    ((Complex.continuous_ofReal.measurable.comp hRe).add
      ((Complex.continuous_ofReal.measurable.comp hIm).mul_const Complex.I))
  convert hC using 1
  funext a
  let R := crossoverArcSimpleRoots (p a)
  let : Finite R := (finite_crossoverArcSimpleRoots (p a)).to_subtype
  let : Fintype R := Fintype.ofFinite R
  change (∑' u : R,g (u,a))=
    Complex.ofReal (∑' u : R,(g (u,a)).re)+Complex.ofReal (∑' u : R,(g (u,a)).im)*Complex.I
  simp only [tsum_fintype,Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_add_distrib,Complex.re_add_im]

end NHBandPoisson
