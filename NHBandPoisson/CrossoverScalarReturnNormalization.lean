module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! In the scalar white-driver case the return ratio integrates to
one under cyclic reanchoring invariance. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def crossoverScalarWhiteReturn (x : I→ℝ) : ℝ :=
  (Fintype.card I:ℝ)/(∑ i,Real.exp (2*x i))

def crossoverCyclicRelog (e : Equiv.Perm I) (r : I) (x : I→ℝ) (i : I) : ℝ :=
  x (e i)-x r

omit [Fintype I] in
theorem measurable_crossoverCyclicRelog (e : Equiv.Perm I) (r : I) :
    Measurable (crossoverCyclicRelog e r) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e i)).sub (measurable_pi_apply r)

theorem measurable_crossoverScalarWhiteReturn :
    Measurable (crossoverScalarWhiteReturn (I:=I)) :=
  measurable_const.div (Finset.measurable_fun_sum _ fun i _ ↦ ((measurable_pi_apply i).const_mul _).exp)

theorem crossoverScalarWhiteReturn_cyclicRelog (e : Equiv.Perm I) (r : I) (x : I→ℝ) :
    crossoverScalarWhiteReturn (crossoverCyclicRelog e r x)=
      Real.exp (2*x r)*crossoverScalarWhiteReturn x := by
  unfold crossoverScalarWhiteReturn
  have hPoint (i : I) : Real.exp (2*crossoverCyclicRelog e r x i)=Real.exp (-(2*x r))*Real.exp (2*x (e i)) := by
    rw [← Real.exp_add]
    congr 1
    unfold crossoverCyclicRelog
    ring
  simp only [hPoint,← Finset.mul_sum,Real.exp_neg]
  rw [show (∑ i,Real.exp (2*x (e i)))=(∑ i,Real.exp (2*x i)) from Equiv.sum_comp (e:I≃I) (fun i ↦ Real.exp (2*x i)),
    div_mul_eq_div_div,div_inv_eq_mul]
  ring

theorem lintegral_crossoverScalarWhiteReturn_eq_one [Nonempty I]
    (μ : Measure (I→ℝ)) [IsProbabilityMeasure μ] (e : I→Equiv.Perm I)
    (hInvariant : ∀ r,μ.map (crossoverCyclicRelog (e r) r)=μ) :
    (∫⁻ x,ENNReal.ofReal (crossoverScalarWhiteReturn x) ∂μ)=1 := by
  let R (x : I→ℝ) := ENNReal.ofReal (crossoverScalarWhiteReturn x)
  let G (r : I) := crossoverCyclicRelog (e r) r
  let N := (Fintype.card I:ℝ)
  let b := (Fintype.card I:ℝ≥0∞)
  have hR : Measurable R := measurable_crossoverScalarWhiteReturn.ennreal_ofReal
  have hG (r : I) : Measurable (G r) := measurable_crossoverCyclicRelog _ _
  have hMap (r : I) : (∫⁻ x,R (G r x) ∂μ)=∫⁻ x,R x ∂μ := by
    rw [← lintegral_map hR (hG r),hInvariant r]
  have hSum (x : I→ℝ) : (∑ r,R (G r x))=b := by
    have hD : 0<∑ i,Real.exp (2*x i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hNonneg : 0≤crossoverScalarWhiteReturn x := div_nonneg (Nat.cast_nonneg _) hD.le
    simp only [R,G,crossoverScalarWhiteReturn_cyclicRelog]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (Real.exp_nonneg _) hNonneg),
      ← Finset.sum_mul]
    change ENNReal.ofReal ((∑ i,Real.exp (2*x i))*(N/(∑ i,Real.exp (2*x i))))=b
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hD.ne']
    exact ENNReal.ofReal_natCast _
  have h : b*(∫⁻ x,R x ∂μ)=b := by
    calc
      _ = ∑ _ : I,∫⁻ x,R x ∂μ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b]
      _ = ∑ r : I,∫⁻ x,R (G r x) ∂μ := Finset.sum_congr rfl fun i _ ↦ (hMap i).symm
      _ = ∫⁻ x,∑ r : I,R (G r x) ∂μ :=
        (lintegral_finsetSum _ fun i _ ↦ hR.comp (hG i)).symm
      _ = _ := by simp only [hSum,lintegral_const,measure_univ,mul_one]
  have hb : b≠0 := by unfold b; exact_mod_cast Fintype.card_ne_zero
  have hb' : b≠⊤ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_right_inj hb hb').mp (h.trans (mul_one b).symm)

end NHBandPoisson
