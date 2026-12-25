module

public import NHBandPoisson.CrossoverDefectPairWeight
public import NHBandPoisson.DiagonalDensity

/-! Each specified scalar defect pays a fixed exponential loss
in the Gaussian units of the two restored coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem setLIntegral_crossoverDefectProductWeight_le {I : Type*} [Fintype I]
    {a B δ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hBa : B ≤ a) (hδ : 0 ≤ δ) :
    let w (x : ℝ) := ENNReal.ofReal (Real.exp (-3*a*crossoverDefectPenalty x+B*|x|))
    let Z := ENNReal.ofReal (Real.exp B * (Real.sqrt (Real.pi / a) + 2 / a))
    (∫⁻ x : I → ℝ × ℝ in {x | ∀ i, δ≤|(x i).1| ∨ δ≤|(x i).2|}, ∏ i, (w (x i).1*w (x i).2)) ≤
      (2 * ENNReal.ofReal (Real.exp (-a * min (δ ^ 2) δ)) * Z ^ 2)^Fintype.card I := by
  classical
  intro w Z
  let S : Set (ℝ × ℝ) := {x | δ≤|x.1| ∨ δ≤|x.2|}
  let E : Set (I → ℝ × ℝ) := {x | ∀ i, x i ∈ S}
  let f (x : ℝ × ℝ) := w x.1 * w x.2
  let g := S.indicator f
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ i : I, (fun x : I → ℝ × ℝ ↦ x i) ⁻¹' S := by
      ext x
      simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ hS.preimage (measurable_pi_apply i)
  have hw : Measurable w := by unfold w crossoverDefectPenalty; fun_prop
  have hg : Measurable g := ((hw.comp measurable_fst).mul (hw.comp measurable_snd)).indicator hS
  have hEq (x : I → ℝ × ℝ) :
      E.indicator (fun y ↦ ∏ i, f (y i)) x = ∏ i, g (x i) := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i _
      exact (indicator_of_mem (hx i) f).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  change (∫⁻ x in E, ∏ i, f (x i)) ≤ _
  rw [← lintegral_indicator hE, lintegral_congr hEq,
    lintegral_pi_prod (fun _ : I ↦ g) (fun _ ↦ hg), Finset.prod_const, Finset.card_univ]
  apply pow_le_pow_left₀ zero_le
  unfold g
  rw [lintegral_indicator hS]
  exact setLIntegral_crossoverDefectPairWeight_le ha hB hBa hδ

theorem setLIntegral_crossoverDefectProductWeight_scaled_le {I : Type*} [Fintype I]
    {c W B δ : ℝ} (hc : 0 < c) (hW : 1 ≤ W) (hB : 0 ≤ B) (hBa : B ≤ c*W) (hδ : 0 ≤ δ) :
    let w (x : ℝ) := ENNReal.ofReal (Real.exp (-3*(c*W)*crossoverDefectPenalty x+B*|x|))
    let C := 2 * (Real.exp B * (Real.sqrt (Real.pi/c)+2/c))^2/Real.pi
    (∫⁻ x : I → ℝ × ℝ in {x | ∀ i, δ≤|(x i).1| ∨ δ≤|(x i).2|}, ∏ i, (w (x i).1*w (x i).2)) ≤
      (ENNReal.ofReal (Real.pi/W))^Fintype.card I *
        (ENNReal.ofReal (C*Real.exp (-c*min (δ^2) δ*W)))^Fintype.card I := by
  intro w C
  have hW' := zero_lt_one.trans_le hW
  have hs := Real.sqrt_pos.mpr hW'
  have hπ := Real.pi_pos
  have hsW : Real.sqrt W ≤ W := by
    have h₁ : 1 ≤ Real.sqrt W := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
    have h := mul_le_mul_of_nonneg_right h₁ hs.le
    simpa only [one_mul, ← pow_two, Real.sq_sqrt hW'.le] using h
  let M := Real.exp B * (Real.sqrt (Real.pi/c)+2/c)
  let Z := Real.exp B * (Real.sqrt (Real.pi/(c*W))+2/(c*W))
  have hZ : Z ≤ M/Real.sqrt W := by
    have hS : Real.sqrt (Real.pi/(c*W)) = Real.sqrt (Real.pi/c) / Real.sqrt W := by
      rw [div_mul_eq_div_div, Real.sqrt_div (by positivity)]
    have hR : 2/(c*W) ≤ (2/c)/Real.sqrt W := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left (by positivity) hs hsW
    unfold Z M
    rw [hS, mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) (Real.exp_nonneg _)
  have hZ₂ : Z^2 ≤ (M^2/Real.pi)*(Real.pi/W) := by
    refine (pow_le_pow_left₀ (by unfold Z; positivity) hZ 2).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hW'.le]
    field_simp
  have h := setLIntegral_crossoverDefectProductWeight_le (I := I) (mul_pos hc hW') hB hBa hδ
  dsimp only at h
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ zero_le ?_ _)
  have hZ' : ENNReal.ofReal Z ^ 2 ≤ ENNReal.ofReal ((M^2/Real.pi)*(Real.pi/W)) := by
    rw [← ENNReal.ofReal_pow (by unfold Z; positivity)]
    exact ENNReal.ofReal_le_ofReal hZ₂
  refine (mul_le_mul' le_rfl hZ').trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (div_nonneg hπ.le hW'.le)]
  congr 1
  unfold C M
  rw [show -(c * W) * min (δ^2) δ = -c * min (δ^2) δ * W by ring]
  ring

end NHBandPoisson
