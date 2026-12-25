module

public import NHBandPoisson.CrossoverConeIsotropicGaussianTangent
public import NHBandPoisson.CrossoverConeSmallTimeTangent
public import NHBandPoisson.CrossoverConeActualEulerGaussianTangent
public import NHBandPoisson.CrossoverConeGramFrobeniusBasis
public import NHBandPoisson.CrossoverCompactCubicTensorMoment

/-! The actual and isotropic approximating cone steps have the very
same normalized Hermitian Gaussian tangent law. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_crossoverConeGramAxis {k : ℕ} (d : K[k]) :
    HasDerivAt (fun t : ℝ ↦ crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ) (Pi.single d t))
      (crossoverConeGramAxisDirection d) 0 := by
  have hShear (p : FlagLowerEntry k) (a : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ)
        (Pi.single (crossoverCholeskyShearAxisLabel p a) t))
        (crossoverConeGramShearDirection p a) 0 := by
    let U := crossoverConeGramShearDirection p a
    let V := crossoverConeGramDiagonalDirection p.2.val
    have hSq : HasDerivAt (fun s : ℝ ↦ s^2/2) 0 0 := by
      convert ((hasDerivAt_id (0:ℝ)).pow 2).div_const 2 using 1 <;> norm_num [id]
    have h := (((hasDerivAt_id (0:ℝ)).smul_const U).const_add (1 : M[k])).add (hSq.smul_const V)
    convert h using 1 <;> try rfl
    · funext t
      exact crossoverConeDiagonalIncrementGram_zero_log_shear_axis p a t
    · simp only [one_smul,zero_smul,add_zero,U]
  rcases d with i | (p | p)
  · have h := (((Real.hasDerivAt_exp 0).sub_const 1).smul_const
      (crossoverConeGramDiagonalDirection i)).const_add (1 : M[k])
    simpa only [id_eq,Real.exp_zero,one_smul,crossoverConeGramAxisDirection,
      crossoverConeDiagonalIncrementGram_zero_log_diagonal_axis] using h
  · simpa only [crossoverCholeskyShearAxisLabel,ite_true,crossoverConeGramAxisDirection] using hShear p 0
  · simpa only [crossoverCholeskyShearAxisLabel,show (1:Fin 2) ≠ 0 by decide,ite_false,
      crossoverConeGramAxisDirection] using hShear p 1

private theorem crossoverConeFactorGramChart_one {k : ℕ} (u : E[k]) :
    crossoverConeFactorGramChart (1 : M[k]) u =
      crossoverConeDiagonalIncrementGram (0 : Fin k → ℝ) (WithLp.ofLp u) := by
  change (1 * _) * (1:M[k])ᴴ = _
  rw [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

theorem fderiv_crossoverConeFactorGramChart_axis {k : ℕ} (d : K[k+1]) :
    fderiv ℝ (crossoverConeFactorGramChart (1 : M[k+1])) 0 (PiLp.single 2 d 1) =
      crossoverConeGramAxisDirection d := by
  let F := crossoverConeFactorGramChart (1 : M[k+1])
  let e : E[k+1] := PiLp.single 2 d 1
  let L : ℝ →L[ℝ] E[k+1] := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL (t : ℝ) : L t = PiLp.single 2 d t := by
    ext i
    by_cases h : i=d <;> simp [L,e,h]
  have hL₁ : L 1 = e := hL 1
  have hF : ContDiff ℝ 1 F := contDiff_crossoverConeFactorGramChart 1 1
  have h := (hF.differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 L.hasDerivAt L.map_zero.symm
  rw [hL₁] at h
  have hEq : F ∘ L =
      (fun t : ℝ ↦ crossoverConeDiagonalIncrementGram (0 : Fin (k+1) → ℝ) (Pi.single d t)) := by
    funext t
    change crossoverConeFactorGramChart (1 : M[k+1]) (L t) = _
    rw [hL,crossoverConeFactorGramChart_one]
    rfl
  rw [hEq] at h
  exact h.deriv.symm.trans (hasDerivAt_crossoverConeGramAxis d).deriv

set_option maxHeartbeats 1800000 in
theorem crossoverCholeskyEndpointTangent_gram_eq_standardReadout (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ =
      crossoverCompactFrobeniusCoordinates (k+1)
        (WithLp.ofLp (crossoverCholeskyEulerCoordinates k p) ∘ (ginibreHermitianRealIndex (k+1)).symm) := by
  let u := crossoverCholeskyEulerCoordinates k p
  let e (d : K[k+1]) := (PiLp.single 2 d 1 : E[k+1])
  let F := crossoverConeFactorGramChart (1 : M[k+1])
  let D := fderiv ℝ F 0
  have hF : ContDiff ℝ 1 F := contDiff_crossoverConeFactorGramChart 1 1
  have hL : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const u
  have hFD : HasDerivAt (fun s : ℝ ↦ F (s • u)) (D u) 0 :=
    (hF.differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hReal (s : ℝ) : F (s • u) = crossoverConeFromCholeskyTerminalState (k+1)
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p)) := by
    change crossoverConeFactorGramChart (1 : M[k+1]) (s • crossoverCholeskyEulerCoordinates k p) = _
    rw [← crossoverCholeskyEulerCoordinates_scale,crossoverConeFactorGramChart_one,
      crossoverConeFromCholeskyStateFromEndpoints_eq_gram]
    unfold crossoverConeDiagonalIncrementGram
    dsimp only
    simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one,
      Matrix.one_mul,crossoverCholeskyGaussianIncrement_crossoverCholeskyEulerCoordinates]
  simp_rw [hReal] at hFD
  have hD : crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ = D u :=
    (hasDerivAt_crossoverConeEndpointChart_scaled k p).deriv.symm.trans hFD.deriv
  rw [hD,crossoverCompactFrobeniusCoordinates_sum_basis]
  have hRep : (∑ d, u d • e d) = u := by
    simpa only [e,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun K[k+1] ℝ).sum_repr u
  conv_lhs => rw [← hRep]
  simp only [map_sum,map_smul]
  let I := ginibreHermitianRealIndex (k+1)
  rw [← I.sum_comp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show D (e d) = crossoverConeGramAxisDirection d from fderiv_crossoverConeFactorGramChart_axis d,
    crossoverConeGramAxisDirection_eq_compactBasis]
  change u d • crossoverCompactHermitianBasis (k+1) (I d) =
    u (I.symm (I d)) • crossoverCompactHermitianBasis (k+1) (I d)
  rw [Equiv.symm_apply_apply]

theorem map_crossoverCholeskyFlatTerminalTangentLaw_gram_is_standard (k : ℕ) :
    (crossoverCholeskyFlatTerminalTangentLaw k : Measure Y[k]).map
      (fun p ↦ crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ) =
      crossoverCompactHermitianGaussian (k+1) 1 := by
  let F (p : Y[k]) := WithLp.ofLp (crossoverCholeskyEulerCoordinates k p)
  let e := ginibreHermitianRealIndex (k+1)
  let R := MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1) × Fin (k+1) ↦ ℝ) e
  let C := crossoverCompactFrobeniusCoordinates (k+1)
  have hF : Measurable F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable.comp
      (measurable_crossoverCholeskyEulerCoordinates k)
  have hRead (x : K[k+1] → ℝ) : R x = x ∘ e.symm := by
    funext i
    unfold R
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hEq : (fun p : Y[k] ↦ crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ) =
      C ∘ R ∘ F := by
    funext p
    exact (crossoverCholeskyEndpointTangent_gram_eq_standardReadout k p).trans
      (congrArg C (hRead (F p)).symm)
  rw [hEq,← Measure.map_map C.continuous.measurable (R.measurable.comp hF),
    ← Measure.map_map R.measurable hF,map_crossoverCholeskyFlatTerminalTangentLaw_components]
  have hMap := (measurePreserving_piCongrLeft (fun _ : Fin (k+1) × Fin (k+1) ↦ gaussianReal 0 1) e).map_eq
  rw [hMap]
  rfl

theorem tendsto_crossoverFreeWeylConeTerminalLaw_standardGaussian (k : ℕ) :
    Tendsto (fun t : Set.Ioi (0:ℝ) ↦ (crossoverFreeWeylConeTerminalLaw t.2 k).map
      (fun Q : M[k+1] ↦ (Real.sqrt (t:ℝ))⁻¹ • (Q-1)))
      (comap Subtype.val (𝓝 (0:ℝ)))
      (𝓝 (⟨crossoverCompactHermitianGaussian (k+1) 1,isProbabilityMeasure_crossoverCompactHermitianGaussian (k+1)⟩ :
        ProbabilityMeasure M[k+1])) := by
  have hEq : (crossoverCholeskyFlatTerminalTangentLaw k).map
      (fun p ↦ crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ) =
      (⟨crossoverCompactHermitianGaussian (k+1) 1,isProbabilityMeasure_crossoverCompactHermitianGaussian (k+1)⟩ :
        ProbabilityMeasure M[k+1]) :=
    ProbabilityMeasure.toMeasure_injective (map_crossoverCholeskyFlatTerminalTangentLaw_gram_is_standard k)
  simpa only [hEq] using tendsto_crossoverFreeWeylConeTerminalLaw_smallTime k

end NHBandPoisson
