module

public import NHBandPoisson.GibbsCoordinateMoment
public import NHBandPoisson.GibbsBandedInteraction
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen's inequality combines the positive interaction estimates
into the dimension-independent local exponential moment of Appendix E.2. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

noncomputable def phaseLocalMomentRate (c α ε : ℝ) : ℝ :=
  ε*c/(2*(1+(2*α)⁻¹))

theorem lintegral_phaseGibbsWeight_exp_localSqNorm_le {D n b : ℕ} {ε α W κ c M : ℝ}
    (hε : 0<ε) (hε' : ε<1/2) (hα : 0<α) (hW : 0≤W) (hκ : 0≤κ) (hc : 0≤c)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hA : A.IsHermitian) (J : Finset (Fin (n+1)))
    {Φ : (Fin (n+1) → ℂ) → ℝ} (hΦ : ∀ g, 0≤Φ g) (hM : Measurable Φ)
    (hDiag : ∀ i, 0≤(A i i).re)
    (hMargin : c≤2*(c-(Real.exp (α*b)-1)*M-ε*M))
    (hCoercive : ∀ x : Fin (n+1) → ℂ, c*(∑ i, ‖x i‖^2)≤phaseQuadraticEnergy A x)
    (hRow : ∀ i, (∑ k, ‖A i k‖)≤M) (hCol : ∀ k, (∑ i, ‖A i k‖)≤M)
    (hBand : ∀ i k, A i k≠0 → openBlockDistance i k≤b)
    (hP : ∀ i g, g∈phaseGibbsDomain J →
      ∃ p : Fin (D+1) → ℂ, vectorPolynomialEval p 1=(Φ g:ℂ) ∧
        ∀ s∈phaseContractionInterval ε, vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ))
    (j : Fin (n+1)) :
    (∫⁻ g, phaseGibbsWeight A J κ W Φ g*ENNReal.ofReal (Real.exp (phaseLocalMomentRate c α ε*W*‖g j‖^2)))≤
      phaseGibbsInteractionConstant D ε*(∫⁻ g, phaseGibbsWeight A J κ W Φ g) := by
  let ι := Fin (n+1)
  let X := ι → ℂ
  let F := phaseGibbsWeight A J κ W Φ
  let R (g : X) (i : ι) := max (phaseGibbsInteraction A ε g i) 0
  let ω (i : ι) := (phaseDecayWeights α j i)^2
  let S := ∑ i, ω i
  let K := 2*(1+(2*α)⁻¹)
  let p (i : ι) := ω i/S
  let C := phaseGibbsInteractionConstant D ε
  have hS : 0<S := Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j,Finset.mem_univ _,by
    dsimp [ω,phaseDecayWeights]
    positivity⟩
  have hK : 0<K := by dsimp [K]; positivity
  have hSK : S≤K := sum_sq_phaseDecayWeights_le hα j
  have hp (i : ι) : 0≤p i := div_nonneg (sq_nonneg _) hS.le
  have hpSum : (∑ i, p i)=1 := by
    dsimp [p]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hS.ne'
  have hPoint (g : X) :
      Real.exp (phaseLocalMomentRate c α ε*W*‖g j‖^2)≤∑ i, p i*Real.exp (ε*W*R g i) := by
    have hC := sq_norm_le_weighted_phaseGibbsInteraction_pos A g j hc hα.le hε.le
      hMargin hCoercive hRow hCol hBand
    change c*‖g j‖^2≤∑ i, ω i*R g i at hC
    have hRel : (∑ i, p i*(ε*W*R g i))=(ε*W/S)*(∑ i, ω i*R g i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by dsimp [p]; ring)
    have hA₁ : ε*W/K≤ε*W/S := div_le_div_of_nonneg_left (by positivity) hS hSK
    have hA₂ : phaseLocalMomentRate c α ε*W*‖g j‖^2=(ε*W/K)*(c*‖g j‖^2) := by
      change ε*c/K*W*‖g j‖^2=_
      ring
    have hJensen : Real.exp (∑ i, p i*(ε*W*R g i))≤∑ i, p i*Real.exp (ε*W*R g i) := by
      simpa only [smul_eq_mul] using
        convexOn_exp.map_sum_le (t := Finset.univ) (w := p) (p := fun i ↦ ε*W*R g i)
          (fun i _ ↦ hp i) hpSum (fun _ _ ↦ Set.mem_univ _)
    refine (Real.exp_le_exp.mpr ?_).trans hJensen
    rw [hA₂,hRel]
    exact (mul_le_mul_of_nonneg_right hA₁ (mul_nonneg hc (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hC (by positivity))
  let H (i : ι) (g : X) := F g*ENNReal.ofReal (Real.exp (ε*W*R g i))
  have hOfReal (g : X) :
      ENNReal.ofReal (Real.exp (phaseLocalMomentRate c α ε*W*‖g j‖^2))≤
        ∑ i, ENNReal.ofReal (p i)*ENNReal.ofReal (Real.exp (ε*W*R g i)) := by
    have h := ENNReal.ofReal_le_ofReal (hPoint g)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hp i) (Real.exp_pos _).le)] at h
    simpa only [ENNReal.ofReal_mul (hp _)] using h
  have hH (i : ι) : Measurable (H i) := by
    exact (measurable_phaseGibbsWeight A J κ W hM).mul
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_phaseGibbsInteraction A ε i).max measurable_const))).ennreal_ofReal
  have hBound (i : ι) : (∫⁻ g, H i g)≤C*(∫⁻ g, F g) :=
    lintegral_phaseGibbsWeight_exp_posInteraction_le hε hε' hW hκ A hA J hΦ hM i (hDiag i) (hP i)
  calc
    _ ≤ ∫⁻ g, ∑ i, ENNReal.ofReal (p i)*H i g := by
      apply lintegral_mono
      intro g
      refine (mul_le_mul_of_nonneg_left (hOfReal g) zero_le).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by dsimp [H]; ring)
    _ = ∑ i, ENNReal.ofReal (p i)*(∫⁻ g, H i g) := by
      rw [lintegral_finsetSum (μ := (volume : Measure X))
        (f := fun i g ↦ ENNReal.ofReal (p i)*H i g) _ (fun i _ ↦ measurable_const.mul (hH i))]
      simp_rw [lintegral_const_mul _ (hH _)]
    _ ≤ ∑ i, ENNReal.ofReal (p i)*(C*(∫⁻ g, F g)) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hBound i) zero_le)
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i),hpSum,
        ENNReal.ofReal_one,one_mul]

end NHBandPoisson
