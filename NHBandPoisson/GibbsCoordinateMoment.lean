module

public import NHBandPoisson.GibbsCoordinateMomentPointwise

/-! The positive part of one coordinate interaction has an exponential
moment bounded independently of the number of phase coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

noncomputable def phaseGibbsInteractionConstant (D : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  1+ENNReal.ofReal (phaseContractionInterpolationConstant D ε)*
    ENNReal.ofReal (((1-2*ε)^2)⁻¹)*ENNReal.ofReal ε

theorem lintegral_phaseGibbsWeight_exp_posInteraction_le {D n : ℕ} {ε W κ : ℝ}
    (hε : 0<ε) (hε' : ε<1/2) (hW : 0≤W) (hκ : 0≤κ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hA : A.IsHermitian) (J : Finset (Fin (n+1)))
    {Φ : (Fin (n+1) → ℂ) → ℝ} (hΦ : ∀ g, 0≤Φ g) (hM : Measurable Φ)
    (i : Fin (n+1)) (hDiag : 0≤(A i i).re)
    (hP : ∀ g∈phaseGibbsDomain J, ∃ p : Fin (D+1) → ℂ, vectorPolynomialEval p 1=(Φ g:ℂ) ∧
      ∀ s∈phaseContractionInterval ε, vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ)) :
    (∫⁻ g, phaseGibbsWeight A J κ W Φ g*
        ENNReal.ofReal (Real.exp (ε*W*max (phaseGibbsInteraction A ε g i) 0)))≤
      phaseGibbsInteractionConstant D ε*(∫⁻ g, phaseGibbsWeight A J κ W Φ g) := by
  let X := Fin (n+1) → ℂ
  let U := phaseContractionInterval ε
  let C := ENNReal.ofReal (phaseContractionInterpolationConstant D ε)
  let B := ENNReal.ofReal (((1-2*ε)^2)⁻¹)
  let F := phaseGibbsWeight A J κ W Φ
  let R (g : X) := phaseGibbsInteraction A ε g i
  let G (g : X) (s : ℝ) := F (phaseScaleCoordinate i s g)
  have hU : MeasurableSet U := measurableSet_Icc
  have hV : volume U=ENNReal.ofReal ε := by
    rw [show U=Icc (1-2*ε) (1-ε) from rfl,Real.volume_Icc]
    congr 1
    ring
  have hF := measurable_phaseGibbsWeight A J κ W hM
  have hG : Measurable (Function.uncurry G) := (hF.comp (measurable_phaseScaleCoordinate i)).comp measurable_swap
  have hM' : Measurable (fun g ↦ ∫⁻ s in U, G g s) :=
    hG.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict U)
  have hBound (g : X) :
      F g*ENNReal.ofReal (Real.exp (ε*W*max (R g) 0))≤F g+C*(∫⁻ s in U, G g s) := by
    by_cases hg : g∈phaseGibbsDomain J
    · by_cases hr : 0<R g
      · obtain ⟨p,hp,hp'⟩ := hP g hg
        rw [max_eq_left hr.le]
        exact (phaseGibbsWeight_mul_exp_interaction_le hε hε' hW hκ A hA J hΦ hM i hDiag g hg hr p hp hp').trans
          (le_add_of_nonneg_left zero_le)
      · rw [max_eq_right (le_of_not_gt hr),mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one]
        exact le_add_of_nonneg_right zero_le
    · have hE : F g=0 := indicator_of_notMem hg _
      simp [hE]
  have hS (s : ℝ) (hs : s∈U) :
      (∫⁻ g, G g s)≤B*(∫⁻ g, F g) := by
    have hl : 0<1-2*ε := by linarith
    have hs₀ : 0<s := hl.trans_le hs.1
    change (∫⁻ g, F (phaseScaleCoordinate i s g))≤_
    rw [lintegral_phaseScaleCoordinate i hs₀ hF]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le hs.1 2))) zero_le
  calc
    _ ≤ ∫⁻ g, F g+C*(∫⁻ s in U, G g s) := lintegral_mono hBound
    _ = (∫⁻ g, F g)+C*(∫⁻ s in U, ∫⁻ g, G g s) := by
      rw [lintegral_add_left hF,lintegral_const_mul _ hM',
        lintegral_lintegral_swap (μ := (volume : Measure X)) (ν := (volume : Measure ℝ).restrict U) hG.aemeasurable]
    _ ≤ (∫⁻ g, F g)+C*(∫⁻ _ in U, B*(∫⁻ g, F g)) := by
      refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact lintegral_mono_ae ((ae_restrict_mem hU).mono hS)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,hV,phaseGibbsInteractionConstant,add_mul,one_mul]
      change _=(∫⁻ g, F g)+(C*B*ENNReal.ofReal ε)*(∫⁻ g, F g)
      ring

end NHBandPoisson
