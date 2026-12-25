module

public import NHBandPoisson.GaussianPencilGate
public import NHBandPoisson.EntryDensity
public import NHBandPoisson.OpenBox

/-! A uniform reciprocal sixth-power bound for the entries, for use
at large thresholds in the evaluation estimate (6.7). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix NNReal

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_open_gaussian_tail (hW : 1 ≤ W) (i j : Site W n) {t : ℝ} (ht : 0 < t) :
    openMatrixLaw W n {X | t < ‖X i j‖} ≤ ENNReal.ofReal (27/t^6) := by
  have hm : MeasurableSet {X : BandMatrix W n | t < ‖X i j‖} :=
    measurableSet_lt measurable_const (measurable_id.eval_matrix (i:=i) (j:=j)).norm
  rw [openMatrixLaw,Measure.map_apply (continuous_assembleOpen W n).measurable hm]
  by_cases hij : OpenAdjacent i.1 j.1
  · let a : OpenDirectedEntry W n := ⟨(i,j),hij⟩
    let S := {z : ℂ | t < ‖z‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.norm
    have he : assembleOpen ⁻¹' {X : BandMatrix W n | t < ‖X i j‖} = Function.eval a ⁻¹' S := by
      ext x
      simp only [S,mem_preimage,mem_ofPred_eq,assembleOpen,dite_eq_left hij]
      rfl
    have hμ := measurePreserving_eval (fun _ : OpenDirectedEntry W n ↦ entryLaw W) a
    rw [he,openSampleLaw,hμ.measure_preimage hS.nullMeasurableSet,entryLaw_eq_circularGaussian]
    let σ := (6*(W:ℝ≥0))⁻¹
    have hσ : 0 < σ := by unfold σ; positivity
    have htail := circularGaussian_measure_norm_gt hσ (t:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at htail
    change circularGaussian σ S ≤ _
    rw [show circularGaussian σ S = _ from htail]
    apply ENNReal.ofReal_le_ofReal
    have hw : 1 ≤ (W:ℝ) := by exact_mod_cast hW
    have hv : 2*(σ:ℝ) ≤ 1 := by
      unfold σ
      push_cast
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      linarith
    have h₁ : -t^2/(2*(σ:ℝ)) ≤ -(t^2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    refine (Real.exp_le_exp.mpr h₁).trans ?_
    have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t^2/3)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (t^2/3))) 3
    rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ)*(t^2/3)=t^2 by norm_num; ring] at h₂
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₂]
  · have he : assembleOpen ⁻¹' {X : BandMatrix W n | t < ‖X i j‖} = ∅ := by
      ext x
      simp [assembleOpen,hij,not_lt_of_ge ht.le]
    rw [he,measure_empty]
    exact bot_le

theorem revisedCore_open_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hn : n ≤ W^2) {P : Site W n → Site W n → Ω → Prop} {a : ℝ}
    (h : ∀ i j, μ {X | P i j X} ≤ ENNReal.ofReal a) :
    μ {X | ∃ i j, P i j X} ≤ ENNReal.ofReal ((W:ℝ)^6*a) := by
  simp only [ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h i j)).trans ?_)
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity :
      (0:ℝ) ≤ (W:ℝ)^6)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hcard : (Fintype.card (Site W n):ℝ) ≤ (W:ℝ)^3 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast (show n*W ≤ W^3 by rw [pow_succ]; gcongr)
  exact (mul_self_le_mul_self (by positivity) hcard).trans_eq (by ring)


end NHBandPoisson

