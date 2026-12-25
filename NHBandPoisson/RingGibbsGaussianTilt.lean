module

public import NHBandPoisson.QuadraticRingIncrementDensity
public import NHBandPoisson.LocalizedTiltTotalVariation
public import NHBandPoisson.GibbsFiniteness

/-! The nonlinear Gibbs reference law is an exact exponential tilt
of the quadratic Gaussian law on the same increment hyperplane. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def ringGibbsLogRatio {ℓ : ℕ} (q W : ℝ) (H : RingIncrements ℓ → ℝ)
    (y : RingIncrements ℓ) : ℝ :=
  (-W*periodicEnergy q y.val+H y)-(-W*quadraticRingEnergy q y.val+H 0)

theorem measurable_ringGibbsLogRatio {ℓ : ℕ} (q W : ℝ) {H : RingIncrements ℓ → ℝ}
    (hH : Measurable H) : Measurable (ringGibbsLogRatio q W H) := by
  have hV := (continuous_periodicEnergy q ℓ).measurable.comp
    (measurable_subtype_coe : Measurable (fun y : RingIncrements ℓ ↦ y.val))
  have hQ : Continuous (fun y : RingIncrements ℓ ↦ quadraticRingEnergy q y.val) := by
    unfold quadraticRingEnergy
    have hMv : Continuous (fun y : RingIncrements ℓ ↦ flatScoreLinear q ℓ y.val) :=
      (flatScoreLinear q ℓ).continuous_of_finiteDimensional.comp continuous_subtype_val
    refine (continuous_finsetSum Finset.univ (fun i _ ↦ ?_)).div_const _
    exact ((continuous_apply i).comp continuous_subtype_val).mul ((continuous_apply i).comp hMv)
  exact ((hV.const_mul (-W)).add hH).sub ((hQ.measurable.const_mul (-W)).add_const _)

set_option maxHeartbeats 6500000 in
theorem ringGibbsLogRatio_tilt_eq_density {q δ W L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (hgap : L < W/2)
    (k : ℕ) {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) :
    let Q : Measure (RingIncrements (k+1)) := quadraticRingGaussianIncrementLaw q W k
    let U := ringGibbsLogRatio q W H
    Integrable (fun y ↦ Real.exp (U y)) Q ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
        Q.tilted U = c • (pinnedIncrementMeasure k).withDensity (gibbsWeight q W H) := by
  intro Q U
  let α := pinnedIncrementMeasure k
  let f := quadraticRingIncrementWeight (ℓ:=k+1) q W
  let g := gibbsWeight q W H
  let E (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp (U y))
  let b := ENNReal.ofReal (Real.exp (-H 0))
  obtain ⟨c,hc₀,hcF,hQ⟩ :=
    exists_quadraticRingGaussianIncrementLaw_eq_density hq hδ hδ' hBulk hW k
  change Q = c • α.withDensity f at hQ
  have hU : Measurable U := measurable_ringGibbsLogRatio q W hH
  have hE : Measurable E := (Real.continuous_exp.measurable.comp hU).ennreal_ofReal
  have hf : Measurable f := measurable_quadraticRingIncrementWeight q W (k+1)
  have hg : Measurable g := measurable_gibbsWeight q W hH
  have hEq (y : RingIncrements (k+1)) : f y*E y = b*g y := by
    unfold f E b g
    rw [quadraticRingIncrementWeight,gibbsWeight,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,← Real.exp_add]
    congr 2
    unfold U ringGibbsLogRatio
    ring
  have hTop : (∫⁻ y, E y ∂Q) ≠ ∞ := by
    rw [hQ,lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ hf hE]
    change c*(∫⁻ y, f y*E y ∂α) ≠ ∞
    simp_rw [hEq]
    rw [lintegral_const_mul _ hg]
    exact (ENNReal.mul_lt_top hcF.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (gibbsWeight_lintegral_ne_top k hq (by linarith) hW.le hgap hH hLip).lt_top)).ne
  have hI : Integrable (fun y ↦ Real.exp (U y)) Q := by
    apply (integrable_toReal_of_lintegral_ne_top hE.aemeasurable hTop).congr
    exact ae_of_all _ fun y ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  let Z := ∫ y, Real.exp (U y) ∂Q
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  have hZ : 0 < Z := integral_exp_pos hI
  let a := ENNReal.ofReal Z⁻¹
  have ha₀ : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZ)
  have hb₀ : b ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  refine ⟨hI,c*(a*b),mul_ne_zero hc₀ (mul_ne_zero ha₀ hb₀),?_,?_⟩
  · exact (ENNReal.mul_lt_top hcF.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top)).ne
  · let D (y : RingIncrements (k+1)) := ENNReal.ofReal (Real.exp (U y)/Z)
    have hD : Measurable D :=
      ((Real.continuous_exp.measurable.comp hU).div_const Z).ennreal_ofReal
    change Q.withDensity D = _
    rw [hQ,withDensity_smul_measure,← withDensity_mul _ hf hD,← smul_smul,
      ← withDensity_smul _ hg]
    congr 2
    funext y
    change f y*D y = (a*b)*g y
    have hDy : D y = a*E y := by
      unfold D a E
      rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    rw [hDy,mul_left_comm,hEq,mul_assoc]

end NHBandPoisson
