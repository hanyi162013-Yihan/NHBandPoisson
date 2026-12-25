module

public import NHBandPoisson.CrossoverConeActualGaussianTangentAgreement
public import NHBandPoisson.CrossoverConeActualEulerCoupling
public import NHBandPoisson.CrossoverConeMeshCouplingCriterion

/-! The derivative of the actual Gram chart is the Hermitian
Frobenius-coordinate readout of the Gaussian tangent. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]

def crossoverConeEulerHermitianReadout (k : ℕ) : E[k+1] →L[ℝ] M[k+1] :=
  fderiv ℝ (crossoverConeFactorGramChart (1 : M[k+1])) 0

theorem crossoverConeEulerHermitianReadout_eq_compact (k : ℕ) (u : E[k+1]) :
    crossoverConeEulerHermitianReadout k u = crossoverCompactFrobeniusCoordinates (k+1)
      (WithLp.ofLp u ∘ (ginibreHermitianRealIndex (k+1)).symm) := by
  let L := crossoverConeEulerHermitianReadout k
  let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
  let I := ginibreHermitianRealIndex (k+1)
  have hRep : (∑ d, u d • e d) = u := by
    simpa only [e,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun K[k+1] ℝ).sum_repr u
  change L u = _
  rw [crossoverCompactFrobeniusCoordinates_sum_basis]
  conv_lhs => rw [← hRep]
  simp only [map_sum,map_smul]
  rw [← I.sum_comp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show L (e d) = crossoverConeGramAxisDirection d from fderiv_crossoverConeFactorGramChart_axis d,
    crossoverConeGramAxisDirection_eq_compactBasis]
  change u d • crossoverCompactHermitianBasis (k+1) (I d) =
    u (I.symm (I d)) • crossoverCompactHermitianBasis (k+1) (I d)
  rw [Equiv.symm_apply_apply]

theorem isHermitian_crossoverConeEulerHermitianReadout (k : ℕ) (u : E[k+1]) :
    (crossoverConeEulerHermitianReadout k u).IsHermitian := by
  rw [crossoverConeEulerHermitianReadout_eq_compact]
  exact isHermitian_crossoverCompactFrobeniusCoordinates _

theorem measurable_crossoverConeEulerHermitianReadout (k : ℕ) :
    Measurable (crossoverConeEulerHermitianReadout k) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact ((crossoverConeEulerHermitianReadout k).continuous.matrix_elem i j).measurable

theorem map_crossoverConeStandardEulerGaussian_hermitian (k : ℕ) :
    (crossoverConeStandardEulerGaussian (k+1) : Measure E[k+1]).map (crossoverConeEulerHermitianReadout k) =
      crossoverCompactHermitianGaussian (k+1) 1 := by
  let I := ginibreHermitianRealIndex (k+1)
  let R := MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1) × Fin (k+1) ↦ ℝ) I
  let U := MeasurableEquiv.toLp 2 (K[k+1] → ℝ)
  let C := crossoverCompactFrobeniusCoordinates (k+1)
  have hC : Measurable C := C.continuous.measurable
  have hR (u : K[k+1] → ℝ) : R u = u ∘ I.symm := by
    funext i
    unfold R
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hEq : (crossoverConeEulerHermitianReadout k : E[k+1] → M[k+1]) =
      C ∘ R ∘ U.symm := by
    funext u
    rw [crossoverConeEulerHermitianReadout_eq_compact]
    change C (WithLp.ofLp u ∘ I.symm) = C (R (WithLp.ofLp u))
    rw [hR]
  let γ := Measure.pi (fun _ : K[k+1] ↦ gaussianReal 0 1)
  have hStd : γ.map U = stdGaussian E[k+1] := map_pi_eq_stdGaussian
  change (stdGaussian E[k+1]).map _ = _
  rw [hEq,← hStd,Measure.map_map (hC.comp (R.measurable.comp U.symm.measurable)) U.measurable]
  have he : (C ∘ R ∘ U.symm) ∘ U = C ∘ R := by
    funext u
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  rw [he,← Measure.map_map hC R.measurable]
  have hPi := (measurePreserving_piCongrLeft
    (fun _ : Fin (k+1) × Fin (k+1) ↦ gaussianReal 0 1) I).map_eq
  rw [show γ.map R = _ from hPi]
  rfl

theorem crossoverConeMatrixFrobeniusNormSq_eulerHermitianReadout (k : ℕ) (u : E[k+1]) :
    crossoverConeMatrixFrobeniusNormSq (crossoverConeEulerHermitianReadout k u) = ‖u‖^2 := by
  let I := ginibreHermitianRealIndex (k+1)
  rw [crossoverConeEulerHermitianReadout_eq_compact,crossoverConeMatrixFrobeniusNormSq_eq_sum,
    ← ginibreHilbertSchmidtSq_eq_sum,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates,
    PiLp.norm_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),← I.sum_comp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Function.comp_apply,I,Equiv.symm_apply_apply,Real.norm_eq_abs,sq_abs]

end NHBandPoisson
