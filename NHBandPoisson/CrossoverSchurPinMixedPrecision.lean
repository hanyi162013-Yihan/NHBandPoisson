module

public import NHBandPoisson.CrossoverSchurPinOrbitalIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A common Haar rotation controls the inverse precision for two distinct
positive Gram fields. Its only loss is the mean log determinant ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [Nonempty J]
local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I

private def pinMean (a : J → ℝ) := (Fintype.card J:ℝ)⁻¹*∑ i, a i

private theorem exp_pinMean_le (a : J → ℝ) :
    Real.exp (pinMean a) ≤ pinMean (fun i ↦ Real.exp (a i)) := by
  have h : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hs : ∑ _i : J, (Fintype.card J:ℝ)⁻¹ = 1 := by simp [h.ne']
  simpa only [pinMean,Finset.mul_sum,smul_eq_mul] using
    convexOn_exp.map_sum_le (t:=Finset.univ) (p:=a) (w:=fun _ ↦ (Fintype.card J:ℝ)⁻¹)
      (fun _ _ ↦ (inv_pos.mpr h).le) hs (fun _ _ ↦ mem_univ _)

private theorem exp_pinMean_log_le {a : J → ℝ} (ha : ∀ i, 0 < a i) :
    Real.exp (pinMean (fun i ↦ Real.log (a i))) ≤ pinMean a := by
  simpa only [Real.exp_log (ha _)] using exp_pinMean_le (fun i ↦ Real.log (a i))

private theorem mixed_pin_reciprocal_bound (p v f s : J → ℝ) (hp : ∀ i, 0 < p i)
    (hf : ∀ i, 0 < f i) (hs : ∀ i, 0 < s i)
    (h : ∀ i, -Real.log (p i) = v i + (Real.log (f i)+Real.log (s i))/2) :
    (pinMean p)⁻¹ ≤ Real.exp (pinMean v) * ((pinMean f + pinMean s)/2) := by
  have hJ := exp_pinMean_log_le hp
  have hI : (pinMean p)⁻¹ ≤ Real.exp (-pinMean (fun i ↦ Real.log (p i))) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hJ
  let t i := (Real.log (f i)+Real.log (s i))/2
  have ht : -pinMean (fun i ↦ Real.log (p i)) = pinMean v + pinMean t := by
    unfold pinMean
    rw [← mul_neg,← Finset.sum_neg_distrib,← mul_add,← Finset.sum_add_distrib]
    exact congrArg ((Fintype.card J:ℝ)⁻¹*·) (Finset.sum_congr rfl (fun i _ ↦ h i))
  have hsite i : Real.exp (t i) ≤ (f i+s i)/2 := by
    have h₂ := exp_pinMean_log_le (J:=Fin 2) (a:=![f i,s i]) (fun j ↦ by fin_cases j <;> first | exact hf i | exact hs i)
    simp only [pinMean,Fintype.card_fin,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Nat.cast_ofNat] at h₂
    simpa only [t,div_eq_inv_mul] using h₂
  have hM : pinMean (fun i ↦ Real.exp (t i)) ≤ (pinMean f+pinMean s)/2 := by
    have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hsite i))
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card J) : (0:ℝ) ≤ Fintype.card J))
    unfold pinMean
    refine hh.trans_eq ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [ht,Real.exp_add] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left ((exp_pinMean_le t).trans hM) (Real.exp_nonneg _))

def crossoverSchurPinMixedPrecision (F S : M) (u : U) : ℝ :=
  ((u.val*F*u.valᴴ) 0 0).re * ((u.val*S*u.valᴴ) 0 0).re / S.det.re

theorem lintegral_inv_mean_crossoverSchurPinMixedPrecision (F S : J → M)
    (hF : ∀ i, (F i).PosDef) (hS : ∀ i, (S i).PosDef) :
    (∫⁻ u, ENNReal.ofReal (((Fintype.card J:ℝ)⁻¹ * ∑ i, crossoverSchurPinMixedPrecision (F i) (S i) u)⁻¹)
      ∂complexUnitaryHaar I) ≤ ENNReal.ofReal (Real.exp ((∑ i, (Real.log (S i).det.re - Real.log (F i).det.re)) /
        (2 * Fintype.card J))) := by
  let n := (Fintype.card J:ℝ)
  let q (A : M) (u : U) := ((u.val*A*u.valᴴ) 0 0).re
  let K (A : M) (u : U) := (crossoverSchurPinOrbitalPrecision A u)⁻¹
  let v i := (Real.log (S i).det.re-Real.log (F i).det.re)/2
  let r := Real.exp (pinMean v)
  have hn : 0<n := by unfold n; exact_mod_cast (Fintype.card_pos (α:=J))
  have hq (A : M) (ha : A.PosDef) (u : U) : 0 < q A u :=
    (Complex.pos_iff.mp ((show (u.val*A*star u.val).PosDef from
      (show IsUnit u.val from Unitary.isUnit_coe).posDef_star_right_conjugate_iff.mpr ha).diag_pos (i:=0))).1
  have hK (A : M) (ha : A.PosDef) (u : U) : 0 < K A u := inv_pos.mpr (crossoverSchurPinOrbitalPrecision_pos ha u)
  have hKm (A : M) : Measurable (K A) := by
    have hU : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
    have hm : Continuous (fun u : U ↦ u.val*A*u.valᴴ) := (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
    have he := (continuous_apply (0:I)).comp ((continuous_apply (0:I)).comp hm)
    exact (((Complex.continuous_re.comp he).measurable.pow_const 2).div_const A.det.re).inv
  have hT (u : U) : (pinMean (fun i ↦ crossoverSchurPinMixedPrecision (F i) (S i) u))⁻¹ ≤
      (r/(2*n)) * (∑ i, (K (F i) u + K (S i) u)) := by
    have hp i : 0 < crossoverSchurPinMixedPrecision (F i) (S i) u := div_pos
      (mul_pos (hq _ (hF i) u) (hq _ (hS i) u)) (Complex.pos_iff.mp (hS i).det_pos).1
    have hlog i : -Real.log (crossoverSchurPinMixedPrecision (F i) (S i) u) =
        v i + (Real.log (K (F i) u)+Real.log (K (S i) u))/2 := by
      change -Real.log (q (F i) u * q (S i) u / (S i).det.re) =
        _ + (Real.log ((q (F i) u)^2/(F i).det.re)⁻¹+Real.log ((q (S i) u)^2/(S i).det.re)⁻¹)/2
      simp only [v,Real.log_inv,Real.log_div (mul_pos (hq _ (hF i) u) (hq _ (hS i) u)).ne'
        (Complex.pos_iff.mp (hS i).det_pos).1.ne',Real.log_div (pow_ne_zero _ (hq _ (hF i) u).ne')
        (Complex.pos_iff.mp (hF i).det_pos).1.ne',Real.log_div (pow_ne_zero _ (hq _ (hS i) u).ne')
        (Complex.pos_iff.mp (hS i).det_pos).1.ne',Real.log_pow,Real.log_mul (hq _ (hF i) u).ne' (hq _ (hS i) u).ne']
      ring
    refine (mixed_pin_reciprocal_bound _ v _ _ hp (fun i ↦ hK _ (hF i) u) (fun i ↦ hK _ (hS i) u) hlog).trans_eq ?_
    simp only [pinMean,Finset.sum_add_distrib]
    change r*((n⁻¹*_+n⁻¹*_)/2) = _
    ring
  have hI (A : M) (hA : A.PosDef) : (∫⁻ u, ENNReal.ofReal (K A u) ∂complexUnitaryHaar I) = 1 :=
    lintegral_inv_crossoverSchurPinOrbitalPrecision hA
  have hc : 0 ≤ r/(2*n) := div_nonneg (Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (r/(2*n)) * ∑ i, (ENNReal.ofReal (K (F i) u)+ENNReal.ofReal (K (S i) u)) ∂complexUnitaryHaar I := by
      apply lintegral_mono
      intro u
      refine (ENNReal.ofReal_le_ofReal (hT u)).trans_eq ?_
      rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ add_nonneg (hK _ (hF i) u).le (hK _ (hS i) u).le)]
      simp_rw [fun i ↦ ENNReal.ofReal_add (hK _ (hF i) u).le (hK _ (hS i) u).le]
    _ = ENNReal.ofReal r := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum (f:=fun i u ↦ ENNReal.ofReal (K (F i) u)+ENNReal.ofReal (K (S i) u)) Finset.univ (fun i _ ↦
        (hKm (F i)).ennreal_ofReal.add (hKm (S i)).ennreal_ofReal)]
      have hpair i : (∫⁻ u, ENNReal.ofReal (K (F i) u)+ENNReal.ofReal (K (S i) u) ∂complexUnitaryHaar I) = 1+1 := by
        rw [lintegral_add_left (f:=fun u ↦ ENNReal.ofReal (K (F i) u)) (hKm (F i)).ennreal_ofReal
          (fun u ↦ ENNReal.ofReal (K (S i) u)),hI _ (hF i),hI _ (hS i)]
      simp_rw [hpair]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [show ((Fintype.card J:ℝ≥0∞)*(1+1)) = ENNReal.ofReal (2*n) by simp [n,ENNReal.ofReal_mul]; ring,
        ← ENNReal.ofReal_mul hc,div_mul_cancel₀ _ (by positivity : 2*n≠0)]
    _ = _ := by
      change ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (Real.exp _)
      apply congrArg (fun t ↦ ENNReal.ofReal (Real.exp t))
      simp only [pinMean,v,← Finset.sum_div]
      ring

end NHBandPoisson
