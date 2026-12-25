module

public import NHBandPoisson.RevisedCoreConeSlab

/-! A uniform small-ball estimate for arbitrary scalar linear forms
under the cofactor-tilted projective law. Singular directions and zero
cofactors need no exclusions. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

namespace NHBandPoisson

variable {m W N : ℕ}
local notation "V" => (Fin m → ℂ)

def revisedCoreLevelSize (N : ℕ) : ℝ := 1/(16*N)

def revisedCoreSmallForm (N : ℕ) (a : V) : Set V :=
  {v | (m:ℝ) * ‖gaussianRowAction a v‖^2 <
    revisedCoreLevelSize N ^ 2 * directionTotal a * directionTotal v}

theorem measurable_revisedCoreSmallForm (N : ℕ) (a : V) :
    MeasurableSet (revisedCoreSmallForm N a) := by
  unfold revisedCoreSmallForm directionTotal gaussianRowAction
  apply measurableSet_lt <;> fun_prop

theorem revisedCore_smallform_smul (N : ℕ) (a : V) (r : ℝ) (hr : 0 < r) (v : V) :
    r • v ∈ revisedCoreSmallForm N a ↔ v ∈ revisedCoreSmallForm N a := by
  have he : gaussianRowAction a (r • v) = (r:ℂ) * gaussianRowAction a v := by
    simp only [gaussianRowAction,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [revisedCoreSmallForm,mem_ofPred_eq,he,revisedCore_real_total,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hr.le,mul_pow]
  rw [mul_left_comm (m:ℝ),mul_left_comm _ (r^2),mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)]

theorem revisedCore_smallform_shell (hm : 4 ≤ m) (hN : 0 < N) (a : V)
    (ha : 0 < directionTotal a) :
    ∃ u : V, directionTotal u = 1 ∧ ∀ v ∈ revisedCoreShell m ∩ revisedCoreSmallForm N a,
      ‖gaussianRowAction u v‖ ≤ 1/(4*N) := by
  let r := (Real.sqrt (directionTotal a))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 * directionTotal a = 1 := by
    unfold r
    rw [inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  refine ⟨r • a,by rw [revisedCore_real_total,hr'],?_⟩
  rintro v ⟨hv,h⟩
  have he : gaussianRowAction (r • a) v = (r:ℂ) * gaussianRowAction a v := by
    simp [gaussianRowAction,Complex.real_smul,Finset.mul_sum,mul_assoc]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : directionTotal v ≤ 8*(m:ℝ) := hv.2
  change (m:ℝ)*‖gaussianRowAction a v‖^2 < _ at h
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_iff_right₀ hm').mp
  calc
    _ = r^2 * (m * ‖gaussianRowAction a v‖^2) := by ring
    _ ≤ r^2 * (revisedCoreLevelSize N^2 * directionTotal a * directionTotal v) := by gcongr
    _ = revisedCoreLevelSize N^2 * (r^2*directionTotal a) * directionTotal v := by ring
    _ ≤ revisedCoreLevelSize N^2 * 1 * (8*m) := by rw [hr']; gcongr
    _ ≤ _ := by unfold revisedCoreLevelSize; field_simp; norm_num

set_option maxHeartbeats 640000 in
theorem revisedCore_scalar_smallball (hm : 4 ≤ m) (hW : W ≤ 2*m) (hN : 0 < N)
    (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (a d : V) :
    (N:ℝ≥0∞) * (∫⁻ v in revisedCoreSmallForm N a, revisedCoreWeight W b d v) ≤
      ENNReal.ofReal (8*revisedCoreMoveCost) * ∫⁻ v, revisedCoreWeight W b d v := by
  let f (v : V) := directionDensity W b d v
  let S := revisedCoreSmallForm N a
  let g := revisedCoreWeight W b d
  have hS : MeasurableSet S := measurable_revisedCoreSmallForm _ _
  by_cases ha : 0 < directionTotal a
  · obtain ⟨u,hu,h⟩ := revisedCore_smallform_shell hm hN a ha
    have hh := revisedCore_slab_integral hm hW hN b hb u d hu
      (revisedCoreShell m ∩ S) ((measurable_revisedCoreShell _).inter hS) inter_subset_left h
    have mf : Measurable f := by
      have hm := (measurable_directionDensity (W:=W) b).comp
        (show Measurable (fun x : V ↦ (d,x)) from measurable_const.prodMk measurable_id)
      simp only [Function.comp_def] at hm
      exact hm
    have he (v : V) : directionPinDensity v * (S.indicator f v) = S.indicator g v := by
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv,indicator_of_mem hv]; rfl
      · rw [indicator_of_notMem hv,indicator_of_notMem hv,mul_zero]
    have hd (r : ℝ) (hr : 0 < r) (v : V) : S.indicator f (r • v) = S.indicator f v := by
      have hf : f (r • v) = f v := by
        rw [show r • v = (r:ℂ) • v from funext fun _ ↦ Complex.real_smul]
        exact directionDensity_smul b d _ (Complex.ofReal_ne_zero.mpr hr.ne') _
      have h₁ : r • v ∈ S ↔ v ∈ S := revisedCore_smallform_smul N a r hr v
      by_cases hv : v ∈ S
      · rw [indicator_of_mem (h₁.mpr hv),indicator_of_mem hv,hf]
      · rw [indicator_of_notMem (mt h₁.mp hv),indicator_of_notMem hv]
    have hp := revisedCore_cone_shell hm (S.indicator f) (mf.indicator hS) hd
    simp_rw [he] at hp
    rw [lintegral_indicator hS,lintegral_indicator hS,Measure.restrict_restrict hS,
      inter_comm S] at hp
    change (N:ℝ≥0∞) * (∫⁻ v in S, g v) ≤ ENNReal.ofReal (8*revisedCoreMoveCost) * ∫⁻ v, g v
    rcases hp with hp|hp
    · refine (mul_le_mul_of_nonneg_left hp zero_le).trans ?_
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hh zero_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
      norm_num
      unfold g
      ring
    · have ht : (∫⁻ v, g v) = ∞ := top_unique (hp.ge.trans (setLIntegral_le_lintegral _ _))
      have h₀ := revisedCoreMoveCost_pos
      rw [ht,ENNReal.mul_top (by positivity)]
      exact le_top
  · have he : S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro v
      exact not_lt.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt ha))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ directionTotal v)).trans
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    simp [show revisedCoreSmallForm N a = ∅ from he]

end NHBandPoisson
