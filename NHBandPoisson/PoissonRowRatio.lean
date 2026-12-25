module

public import NHBandPoisson.PoissonSecondZero
public import NHBandPoisson.PoissonMarkThreshold

/-! The ratio in Section 7.2 is the quotient of the two characteristic
polynomials. Its inverse derivative is a row applied to the residue
projector, with no normalization of the null vector needed. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def poissonRowRatio (X : BandMatrix W n) (i : Site W n) (b : BandVector W n) (z : ℂ) :=
  X.charpoly.eval z / (X.updateRow i b).charpoly.eval z

def poissonReplacementAction (X : BandMatrix W n) (i : Site W n) (b : BandVector W n) (z : ℂ) :=
  (((z • (1 : BandMatrix W n)) i - b) ᵥ* spectralResidueProjector X z) i

theorem analyticOnNhd_poissonRowRatio (X : BandMatrix W n) (i : Site W n)
    (b : BandVector W n) {S : Set ℂ} (h : ∀ z ∈ S, (X.updateRow i b).charpoly.eval z ≠ 0) :
    AnalyticOnNhd ℂ (poissonRowRatio X i b) S :=
  fun z hz ↦ (AnalyticOnNhd.eval_polynomial X.charpoly z (mem_univ _)).div
    (AnalyticOnNhd.eval_polynomial (X.updateRow i b).charpoly z (mem_univ _)) (h z hz)

theorem poissonReplacementAction_eq (X : BandMatrix W n) (i : Site W n) (b : BandVector W n)
    (z : ℂ) : poissonReplacementAction X i b z =
      (X.updateRow i b).charpoly.eval z / X.charpoly.derivative.eval z := by
  let M := z • (1 : BandMatrix W n) - X
  let v := (z • (1 : BandMatrix W n)) i - b
  have h : z • (1 : BandMatrix W n) - X.updateRow i b = M.updateRow i v := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp [v]
    · simp [M,Matrix.updateRow_ne hj]
  have hd : (M.updateRow i v).det = (v ᵥ* M.adjugate) i := by
    rw [← Matrix.det_transpose,← Matrix.updateCol_transpose,← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec,← Matrix.adjugate_transpose,Matrix.mulVec_transpose]
  rw [eval_charpoly_eq_det_smul_sub,h,hd,div_eq_inv_mul]
  unfold poissonReplacementAction spectralResidueProjector
  rw [Matrix.vecMul_smul]
  rfl

theorem poissonRowRatio_deriv_mul_action (X : BandMatrix W n) (i : Site W n)
    (b : BandVector W n) {z : ℂ} (hs : X.charpoly.Separable) (hz : X.charpoly.IsRoot z)
    (hp : (X.updateRow i b).charpoly.eval z ≠ 0) :
    deriv (poissonRowRatio X i b) z * poissonReplacementAction X i b z = 1 := by
  have hn := eval_derivative_ne_zero_of_root_separable hs hz
  have hd : HasDerivAt (poissonRowRatio X i b)
      (X.charpoly.derivative.eval z / (X.updateRow i b).charpoly.eval z) z := by
    have he := (X.charpoly.hasDerivAt z).div ((X.updateRow i b).charpoly.hasDerivAt z) hp
    change HasDerivAt (poissonRowRatio X i b)
      ((X.charpoly.derivative.eval z * (X.updateRow i b).charpoly.eval z -
        X.charpoly.eval z * (X.updateRow i b).charpoly.derivative.eval z) /
        (X.updateRow i b).charpoly.eval z ^ 2) z at he
    rw [show X.charpoly.eval z = 0 from hz, zero_mul, sub_zero,
      show X.charpoly.derivative.eval z * (X.updateRow i b).charpoly.eval z /
        (X.updateRow i b).charpoly.eval z ^ 2 =
          X.charpoly.derivative.eval z / (X.updateRow i b).charpoly.eval z by field_simp] at he
    exact he
  rw [hd.deriv,poissonReplacementAction_eq]
  field_simp

theorem poissonRowRatio_deriv_lower (X : BandMatrix W n) (i : Site W n)
    (b : BandVector W n) {z : ℂ} (hs : X.charpoly.Separable) (hz : X.charpoly.IsRoot z)
    (hp : (X.updateRow i b).charpoly.eval z ≠ 0)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (ha : ‖poissonReplacementAction X i b z‖ ≤ A * Real.sqrt t) :
    (Real.sqrt t)⁻¹ / A ≤ ‖deriv (poissonRowRatio X i b) z‖ := by
  have he := congrArg norm (poissonRowRatio_deriv_mul_action X i b hs hz hp)
  rw [norm_mul,norm_one] at he
  by_cases h : t = 0
  · simp [h]
  have hpos := Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h))
  rw [div_le_iff₀ hA,← one_div,div_le_iff₀ hpos,mul_assoc]
  exact he.ge.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

end NHBandPoisson
