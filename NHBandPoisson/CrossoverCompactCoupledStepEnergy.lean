module

public import NHBandPoisson.CrossoverCompactHeatChartWeight
public import NHBandPoisson.GinibreSpectralBridgeWindowMoments
public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.GaussianProductSquareSumBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Squared chordal energies of either coupled step have
second moments of order the square of the heat time. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

theorem ginibreAngularStepEnergy_hermitian_exponential_le {k : ℕ}
    (X : Matrix (Fin k) (Fin k) ℂ) (hX : X.IsHermitian) (u : ComplexUnitary (Fin k))
    (hu : u.val=ginibreMatrixExponential (Complex.I • X)) :
    ginibreAngularStepEnergy u≤ginibreHilbertSchmidtSq X := by
  rw [ginibreHermitian_exp_eq_unitary_angle_orbit X hX u hu,ginibreAngularStepEnergy_conj,
    ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX,ginibreAngularStepEnergy_diagonal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Real.norm_eq_abs,sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=hX.eigenvalues i)) 2

theorem ginibreAngularStepEnergy_crossoverCompactGaussianStep_le {k : ℕ}
    {t : ℝ} (ht : 0<t) (x : Fin k×Fin k→ℝ) :
    ginibreAngularStepEnergy (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x))≤
      t*(∑ p,x p^2) := by
  let y := crossoverCompactHeatCoordinates t x
  let X := ginibreHermitianCoordinateMap k y
  have hX : X.IsHermitian := by
    dsimp only [X]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates y
  have h := ginibreAngularStepEnergy_hermitian_exponential_le X hX (ginibreHermitianCoordinateExp y)
    (by rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply])
  exact h.trans_eq (ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht x)

theorem exists_lintegral_crossoverCompactHeatStep_energy_sq_le (k : ℕ) (hk : 0<k) :
    ∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ t : ℝ,0<t → t≤T →
      (∫⁻ u,ENNReal.ofReal ((ginibreAngularStepEnergy u)^2)
        ∂(complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)) ≤
          ENNReal.ofReal (C*t^2) := by
  obtain ⟨T,a,B,hT,ha,hB,H⟩ := exists_ginibreSpectralHeatStep_exponentialEnergy_le k hk
  let C := ((2:ℝ)/a^2)*B
  refine ⟨T,C,hT,by unfold C; positivity,?_⟩
  intro t ht htT
  let μ := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
  let f (u : ComplexUnitary (Fin k)) :=
    ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy u/t))
  let A := (2:ℝ)*(t/a)^2
  have hA : 0≤A := by unfold A; positivity
  have hf : Measurable f := ((measurable_ginibreAngularStepEnergy.const_mul _).div_const _).exp.ennreal_ofReal
  calc
    _ ≤ ∫⁻ u,ENNReal.ofReal A*f u ∂μ := by
      apply lintegral_mono
      intro u
      change ENNReal.ofReal ((ginibreAngularStepEnergy u)^2)≤
        ENNReal.ofReal A*ENNReal.ofReal (Real.exp (a*ginibreAngularStepEnergy u/t))
      rw [← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      simpa [f,A,Nat.factorial_succ,Nat.factorial_zero]
        using ginibre_energy_pow_le_exp ht ha (ginibreAngularStepEnergy_nonneg u) 2
    _ = ENNReal.ofReal A*(∫⁻ u,f u ∂μ) := lintegral_const_mul _ hf
    _ ≤ ENNReal.ofReal A*ENNReal.ofReal B := mul_le_mul' le_rfl (H t ht htT)
    _ = _ := by rw [← ENNReal.ofReal_mul hA]; congr 1; unfold A C; rw [div_pow]; ring

theorem exists_lintegral_crossoverCompactGaussianStep_energy_sq_le (k : ℕ) :
    ∃ C>0,∀ t>0,
      (∫⁻ x : Fin k×Fin k→ℝ,ENNReal.ofReal
        ((ginibreAngularStepEnergy (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)))^2)
        ∂Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1))≤ENNReal.ofReal (C*t^2) := by
  let I := Fin k×Fin k
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let S (x : I→ℝ) := ∑ p,x p^2
  have hLp : MemLp S 2 μ := by
    have h (i : I) : MemLp (fun x : I→ℝ ↦ x i^2) 2 μ :=
      (memLp_sq_gaussianReal_zero 1).comp_measurePreserving (measurePreserving_eval _ i)
    simpa only [S,Finset.sum_apply] using
      memLp_finsetSum (s := Finset.univ) (fun i _ ↦ h i)
  have hI : Integrable (fun x ↦ (S x)^2) μ := hLp.integrable_sq
  let C := 1+∫ x,(S x)^2 ∂μ
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  have hPoint (x : I→ℝ) : (ginibreAngularStepEnergy
      (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)))^2≤t^2*(S x)^2 :=
    (pow_le_pow_left₀ (ginibreAngularStepEnergy_nonneg _)
      (ginibreAngularStepEnergy_crossoverCompactGaussianStep_le ht x) 2).trans_eq (mul_pow ..)
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal (t^2*(S x)^2) ∂μ :=
      lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hPoint x)
    _ = ENNReal.ofReal (t^2*∫ x,(S x)^2 ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (ae_of_all _ fun x ↦ by positivity),
        integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      unfold C
      nlinarith only [sq_nonneg t])

end NHBandPoisson
