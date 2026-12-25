module

public import NHBandPoisson.RevisedCoreSourceMoment

/-! A large evaluation operator forces a large target-to-source ratio
with positive probability after averaging over the two sets of sources.
All constants are independent of the observed path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W : ℕ} {I : Type*} [Fintype I]
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2
local notation "σ" => ((6*(W:ℝ≥0))⁻¹)
local notation "μ" => (revisedCoreEndLaw W)

theorem revisedCore_source_moment (hW : 0 < W) (V : Fin 2 → M) (i : R) :
    (∫⁻ Z, ENNReal.ofReal (revisedCoreSource V i Z) ∂μ) ≤
      ENNReal.ofReal (3 * Real.sqrt 3 * Real.sqrt W) := by
  let ν := Measure.pi (fun _ : R ↦ circularGaussian σ)
  have hp : MeasurePreserving (fun p : M × (R → ℂ) ↦ p.1.updateRow i p.2) ((μ).prod ν) μ :=
    revisedCore_resample (fun _ ↦ ν) i
  let F Z := ENNReal.ofReal (revisedCoreSource V i Z)
  have hm : Measurable F := (measurable_revisedCoreSource V i).ennreal_ofReal
  change (∫⁻ Z, F Z ∂μ) ≤ _
  rw [← hp.lintegral_comp hm,lintegral_prod _
    (show Measurable (fun p : M × (R → ℂ) ↦ F (p.1.updateRow i p.2)) from
      hm.comp hp.measurable).aemeasurable]
  refine le_trans (b:=∫⁻ _Z, ENNReal.ofReal (3 * Real.sqrt 3 * Real.sqrt W) ∂μ)
    (lintegral_mono ?_) (by rw [lintegral_const,measure_univ,mul_one])
  intro Z
  simp only [F,revisedCoreSource_update]
  exact revisedCore_source_bound hW _

theorem revisedCore_source_tail (hW : 0 < W) (V : Fin 2 → M) (i : R) :
    (μ).real {Z | 32768 * Real.sqrt W ≤ revisedCoreSource V i Z} ≤ 1/4096 := by
  have hp := revisedCore_markov μ _
    (measurable_revisedCoreSource V i).ennreal_ofReal.aemeasurable
    (by positivity : 0 < 32768 * Real.sqrt W) (revisedCore_source_moment hW V i)
  rw [show 3 * Real.sqrt 3 * Real.sqrt W / (32768 * Real.sqrt W) =
    3 * Real.sqrt 3 / 32768 by field_simp] at hp
  have he : 3 * Real.sqrt 3 / 32768 ≤ 1/4096 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [Measure.real,← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4096)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans (measure_mono ?_) (hp.trans (ENNReal.ofReal_le_ofReal he)))
  exact fun _ hz ↦ ENNReal.ofReal_le_ofReal hz

def revisedCoreRatioLevel (s : ℝ) := (s/1048576)^2

theorem revisedCoreEvaluator_ratio_tail (hW : 0 < W) (P : Matrix I R ℂ)
    (V : Fin 2 → M) (hdet : ∀ᵐ X ∂μ, (revisedCoreRestrict V X).det ≠ 0)
    (b : Fin 2) {s : ℝ} (hs : 0 < s) (hb : s ≤ revisedCoreHS W (revisedCoreEvaluator P V b)) :
    (W:ℝ)/1024 ≤ ∑ i, (μ).real {Z |
      revisedCoreRatioLevel s * (revisedCoreSource V i Z)^2 <
        ‖revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹‖^2} := by
  have hm : s^2 * W ≤ matrixSquareMass (revisedCoreEvaluator P V b) := by
    rw [revisedCoreHS,le_div_iff₀ (by positivity)] at hb
    have he := pow_le_pow_left₀ (by positivity) hb 2
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (matrixSquareMass_nonneg _)] at he
  let D (i : R) := {Z : M | revisedCoreRatioLevel s * (revisedCoreSource V i Z)^2 <
      ‖revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹‖^2}
  let S (i : R) := {Z : M | 32768 * Real.sqrt W ≤ revisedCoreSource V i Z}
  have hl (i : R) : (μ).real {Z | s^2 * W/512 ≤
      ‖revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹‖^2} ≤ (μ).real (D i) + 1/4096 := by
    refine le_trans (measureReal_mono («μ»:=μ) (s₂:=D i ∪ S i) ?_) ((measureReal_union_le (D i) (S i)).trans
      (add_le_add le_rfl (revisedCore_source_tail hW V i)))
    intro Z hz
    by_cases hh : Z ∈ S i
    · exact Or.inr hh
    left
    have he := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hh) 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at he
    refine lt_of_lt_of_le (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left he (show 0 ≤ revisedCoreRatioLevel s from sq_nonneg _)) ?_) hz
    unfold revisedCoreRatioLevel
    linarith [show 0 < s^2 * (W:ℝ) by positivity]
  have hu := (revisedCoreEvaluator_tail hW P V hdet b (by positivity) hm).trans
    (Finset.sum_le_sum fun i _ ↦ hl i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card (Site W 2):ℝ) = 2*W by simp [Site]] at hu
  change (W:ℝ)/1024 ≤ ∑ i, (μ).real (D i)
  linarith [Nat.cast_nonneg (α:=ℝ) W]

end NHBandPoisson
