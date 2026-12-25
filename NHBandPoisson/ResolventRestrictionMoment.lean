module

public import NHBandPoisson.ResolventRestrictionIdentity
public import NHBandPoisson.PinnedRatioMoments
public import Mathlib.Data.Fin.VecNotation

/-! Hölder bounds the resolvent comparison by the three moments of each
term on the cut. The comparison applies to full boxes and to minors. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_scalarSquarePower_mul_three_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g h : Ω → ℂ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (q : ℝ) :
    (∫⁻ ω, scalarSquarePower (q/3) (f ω*g ω*h ω) ∂μ) ≤
      (∫⁻ ω, scalarSquarePower q (f ω) ∂μ)^(1/3 : ℝ) *
      (∫⁻ ω, scalarSquarePower q (g ω) ∂μ)^(1/3 : ℝ) *
      (∫⁻ ω, scalarSquarePower q (h ω) ∂μ)^(1/3 : ℝ) := by
  let F : Fin 3 → Ω → ℝ≥0∞ := ![scalarSquarePower q ∘ f, scalarSquarePower q ∘ g, scalarSquarePower q ∘ h]
  have hF (i : Fin 3) : AEMeasurable (F i) μ := by
    fin_cases i
    · exact ((measurable_scalarSquarePower q).comp hf).aemeasurable
    · exact ((measurable_scalarSquarePower q).comp hg).aemeasurable
    · exact ((measurable_scalarSquarePower q).comp hh).aemeasurable
  have H := lintegral_prod_root_le μ (by decide : 0<3) F hF
  simp only [F,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Nat.cast_ofNat,Function.comp_apply,mul_one] at H
  simp_rw [scalarSquarePower_rpow q _ (by norm_num : (0:ℝ)≤1/3),mul_one_div] at H ⊢
  simp only [scalarSquarePower_mul,mul_assoc]
  exact H

theorem lintegral_inverseRestrictionDifference_le {Ω I J : Type*}
    [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) (T : Ω → Matrix I I ℂ) (hTm : Measurable T) (e : J ↪ I)
    [DecidablePred (· ∈ Set.range e)] (x y : J) {q : ℝ} (hq : 0<q) (hq' : q≤1)
    (S : Finset (J × RestrictionExterior e)) (A B C : ℝ≥0∞)
    (hDet : ∀ᵐ ω ∂μ, (T ω).det ≠ 0 ∧ ((T ω).submatrix e e).det ≠ 0)
    (hSupp : ∀ᵐ ω ∂μ, ∀ u : J, ∀ v : RestrictionExterior e, (u,v) ∉ S → T ω (e u) v.val=0)
    (hA : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q (((T ω).submatrix e e)⁻¹ x b.1) ∂μ) ≤ A)
    (hB : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q (T ω (e b.1) b.2.val) ∂μ) ≤ B)
    (hC : ∀ b ∈ S, (∫⁻ ω, scalarSquarePower q ((T ω)⁻¹ b.2.val (e y)) ∂μ) ≤ C) :
    (∫⁻ ω, scalarSquarePower (q/3) ((T ω)⁻¹ (e x) (e y)-((T ω).submatrix e e)⁻¹ x y) ∂μ) ≤
      (S.card : ℝ≥0∞)*(A^(1/3 : ℝ)*B^(1/3 : ℝ)*C^(1/3 : ℝ)) := by
  classical
  let p := q/3
  let F (b : J × RestrictionExterior e) (ω : Ω) := ((T ω).submatrix e e)⁻¹ x b.1
  let G (b : J × RestrictionExterior e) (ω : Ω) := T ω (e b.1) b.2.val
  let H (b : J × RestrictionExterior e) (ω : Ω) := (T ω)⁻¹ b.2.val (e y)
  have hSub : Measurable (fun ω ↦ (T ω).submatrix e e) :=
    (continuous_id.matrix_submatrix e e).measurable.comp hTm
  have hF (b : J × RestrictionExterior e) : Measurable (F b) :=
    (measurable_complexMatrixInverse.comp hSub).eval_matrix (i := x) (j := b.1)
  have hG (b : J × RestrictionExterior e) : Measurable (G b) :=
    hTm.eval_matrix (i := e b.1) (j := b.2.val)
  have hH (b : J × RestrictionExterior e) : Measurable (H b) :=
    (measurable_complexMatrixInverse.comp hTm).eval_matrix (i := b.2.val) (j := e y)
  calc
    _ ≤ ∫⁻ ω, ∑ b ∈ S, scalarSquarePower p (F b ω*G b ω*H b ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hDet,hSupp] with ω hD hS
      rw [inverse_submatrix_apply_sub_inverse_eq_sum (T ω) e hD.1 hD.2,scalarSquarePower_neg]
      have hEq : (∑ u : J, ∑ v : RestrictionExterior e, F (u,v) ω*G (u,v) ω*H (u,v) ω) =
          ∑ b ∈ S, F b ω*G b ω*H b ω := by
        have hProd : (∑ u : J, ∑ v : RestrictionExterior e, F (u,v) ω*G (u,v) ω*H (u,v) ω) =
            ∑ b : J × RestrictionExterior e, F b ω*G b ω*H b ω :=
          (Fintype.sum_prod_type (fun b : J × RestrictionExterior e ↦ F b ω*G b ω*H b ω)).symm
        rw [hProd]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        have h0 : G b ω=0 := hS b.1 b.2 (by simpa using hb)
        simp only [h0,mul_zero,zero_mul]
      change scalarSquarePower p (∑ u : J, ∑ v : RestrictionExterior e, F (u,v) ω*G (u,v) ω*H (u,v) ω) ≤ _
      rw [hEq]
      exact scalarSquarePower_finset_sum_le (by dsimp [p]; positivity) (by dsimp [p]; linarith)
        S (fun b ↦ F b ω*G b ω*H b ω)
    _ = ∑ b ∈ S, ∫⁻ ω, scalarSquarePower p (F b ω*G b ω*H b ω) ∂μ :=
      lintegral_finsetSum S (fun b _ ↦ (measurable_scalarSquarePower p).comp (((hF b).mul (hG b)).mul (hH b)))
    _ ≤ ∑ _b ∈ S, A^(1/3 : ℝ)*B^(1/3 : ℝ)*C^(1/3 : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      refine (lintegral_scalarSquarePower_mul_three_le μ (F b) (G b) (H b) (hF b) (hG b) (hH b) q).trans ?_
      exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (hA b hb) (by norm_num))
        (ENNReal.rpow_le_rpow (hB b hb) (by norm_num))) (ENNReal.rpow_le_rpow (hC b hb) (by norm_num))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

end NHBandPoisson
