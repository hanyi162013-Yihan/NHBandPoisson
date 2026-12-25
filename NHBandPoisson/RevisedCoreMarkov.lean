module

public import NHBandPoisson.RevisedCoreComparison
public import NHBandPoisson.MatrixSquareMassProducts
public import NHBandPoisson.GaussianJoiningBondMoment

/-! Section 6.2. Applying the two Markov bounds separately to a boundary
matrix and its action on the column direction avoids an independence
assumption. In the squared directional statistic the Frobenius norm
cancels, so the resulting tail bound is independent of the bandwidth. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W : ℕ} {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

def revisedCoreHS (W : ℕ) (A : Matrix I J ℂ) :=
  Real.sqrt (matrixSquareMass A) / Real.sqrt W

def revisedCoreDirection (W : ℕ) (A : Matrix I J ℂ) (v : EuclideanSpace ℂ J) :=
  (‖A.toEuclideanLin v‖ / (revisedCoreHS W A * ‖v‖))^2

theorem revisedCoreHS_pos_of_action {A : Matrix I J ℂ} {v : EuclideanSpace ℂ J}
    (hW : 0 < W) (h : 0 < ‖A.toEuclideanLin v‖) : 0 < revisedCoreHS W A ∧ 0 < ‖v‖ := by
  have ha : A ≠ 0 := by
    intro he
    rw [he,map_zero,LinearMap.zero_apply,norm_zero] at h
    exact lt_irrefl _ h
  have hv : v ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at h
    exact lt_irrefl _ h
  have hp : 0 < matrixSquareMass A := by
    by_contra! hn
    apply ha
    ext i j
    exact norm_eq_zero.mp (by nlinarith [(norm_sq_le_matrixSquareMass A i j).trans hn])
  exact ⟨div_pos (Real.sqrt_pos_of_pos hp) (by positivity),norm_pos_iff.mpr hv⟩

theorem revisedCoreDirection_large (hW : 0 < W) (A : Matrix I J ℂ)
    (v : EuclideanSpace ℂ J) {ε : ℝ} (hε : 0 < ε)
    (hs : revisedCoreHS W A ≤ ε^3) (h : ε*‖v‖ < ‖A.toEuclideanLin v‖) :
    1/ε^4 ≤ revisedCoreDirection W A v := by
  obtain ⟨hA,hv⟩ := revisedCoreHS_pos_of_action hW
    ((mul_nonneg hε.le (norm_nonneg v)).trans_lt h)
  have ht : 1/ε^2 ≤ ‖A.toEuclideanLin v‖ / (revisedCoreHS W A * ‖v‖) := by
    rw [le_div_iff₀ (mul_pos hA hv)]
    calc
      _ ≤ (1/ε^2)*(ε^3*‖v‖) := by gcongr
      _ = ε*‖v‖ := by field_simp
      _ ≤ _ := h.le
  rw [show 1/ε^4 = (1/ε^2)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) ht 2

theorem revisedCore_markov (μ : Measure Ω) (F : Ω → ℝ≥0∞)
    (hm : AEMeasurable F μ) {C t : ℝ} (ht : 0 < t)
    (h : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal C) :
    μ {x | ENNReal.ofReal t ≤ F x} ≤ ENNReal.ofReal (C/t) := by
  rw [ENNReal.ofReal_div_of_pos ht]
  exact (meas_ge_le_lintegral_div hm (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top).trans (by gcongr)

/-- The scaled first moment supplied by interval evaluation (6.7). -/
def RevisedCoreEvaluation (μ : Measure Ω) (W : ℕ) (A : Ω → Matrix I J ℂ) (ε B : ℝ) : Prop :=
  Measurable A ∧ (∫⁻ t, ENNReal.ofReal (revisedCoreHS W (A t)) ∂μ) ≤ ENNReal.ofReal (B*ε^6)

/-- The clipped second moment from (6.6) together with the omitted
probability from (6.5), after integrating the exterior rows. -/
def RevisedCoreClippedDirection (μ : Measure Ω) (W : ℕ) (A : Ω → Matrix I J ℂ)
    (v : Ω → EuclideanSpace ℂ J) (B : ℝ) : Prop :=
  ∃ S : Set Ω, μ S ≤ ENNReal.ofReal (B/(W:ℝ)^3) ∧
    let g t := ENNReal.ofReal (revisedCoreDirection W (A t) (v t))
    AEMeasurable (Sᶜ.indicator g) μ ∧ (∫⁻ t, Sᶜ.indicator g t ∂μ) ≤ ENNReal.ofReal B

set_option maxHeartbeats 600000 in
theorem revisedCore_action_tail (μ : Measure Ω) (hW : 0 < W) (A : Ω → Matrix I J ℂ)
    (v : Ω → EuclideanSpace ℂ J) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 2) (hScale : 1/(W:ℝ) ≤ ε)
    (he : RevisedCoreEvaluation μ W A ε B)
    (hd : RevisedCoreClippedDirection μ W A v B) :
    μ {t | ε * ‖v t‖ < ‖(A t).toEuclideanLin (v t)‖} ≤ ENNReal.ofReal (4*B*ε^3) := by
  let H t := ENNReal.ofReal (revisedCoreHS W (A t))
  let g t := ENNReal.ofReal (revisedCoreDirection W (A t) (v t))
  obtain ⟨S,hS,hm,hg⟩ := hd
  let U := {t | ENNReal.ofReal (ε^3) ≤ H t}
  let V := {t | ENNReal.ofReal (1/ε^4) ≤ Sᶜ.indicator g t}
  have hH : Measurable H :=
    ((measurable_matrixSquareMass.comp he.1).sqrt.div_const _).ennreal_ofReal
  have hU : μ U ≤ ENNReal.ofReal (B*ε^3) := by
    refine (revisedCore_markov μ H hH.aemeasurable (by positivity : 0 < ε^3) he.2).trans_eq ?_
    congr 1
    field_simp
  have hV : μ V ≤ ENNReal.ofReal (2*B*ε^3) := by
    refine (revisedCore_markov μ (Sᶜ.indicator g) hm
      (by positivity : 0 < 1/ε^4) hg).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B*ε^3*ε := by field_simp
      _ ≤ B*ε^3*2 := by gcongr
      _ = _ := by ring
  have hS' : μ S ≤ ENNReal.ofReal (B*ε^3) := by
    refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show B/(W:ℝ)^3 = B*(1/(W:ℝ))^3 by ring]
    gcongr
  have hSub : {t | ε * ‖v t‖ < ‖(A t).toEuclideanLin (v t)‖} ⊆ S ∪ U ∪ V := by
    intro t ht
    by_cases hs : t ∈ S
    · exact Or.inl (Or.inl hs)
    by_cases hu : ε^3 ≤ revisedCoreHS W (A t)
    · exact Or.inl (Or.inr (ENNReal.ofReal_le_ofReal hu))
    right
    change ENNReal.ofReal (1/ε^4) ≤ Sᶜ.indicator g t
    rw [Set.indicator_of_mem (show t ∈ Sᶜ from hs)]
    exact ENNReal.ofReal_le_ofReal (revisedCoreDirection_large hW (A t) (v t) hε
      (le_of_not_ge hu) ht)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hS' hU)) hV |>.trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem revisedCoreTolerance_bounds (W r : ℕ) (hW : 0 < W) {d : ℝ} (hd : 0 < d) :
    1/(W:ℝ) ≤ revisedCoreTolerance W r d ∧ revisedCoreTolerance W r d ≤ 2 := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  unfold revisedCoreTolerance
  refine ⟨le_add_of_nonneg_left (Real.exp_pos _).le,?_⟩
  have h := Real.exp_le_one_iff.mpr (show -d*(r:ℝ)/W ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  linarith [div_le_self zero_le_one hw]

end NHBandPoisson
