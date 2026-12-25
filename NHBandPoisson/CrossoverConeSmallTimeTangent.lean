module

public import NHBandPoisson.CrossoverConeEndpointChartTangent
public import NHBandPoisson.CrossoverFreeConeTangentLaw
public import Mathlib.Analysis.Calculus.DSlope

/-! The rescaled free cone endpoint converges to the Hermitian
symmetrization of the independent Gaussian triangular coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

private theorem continuous_dslope_realExp_zero : Continuous (dslope Real.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    exact continuousAt_dslope_same.mpr (Real.differentiable_exp _)
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

private theorem realExp_eq_add_scaled_dslope (s x : ℝ) :
    Real.exp (s*x)=1+s*(x*dslope Real.exp 0 (s*x)) := by
  have h := sub_smul_dslope Real.exp 0 (s*x)
  simp only [sub_zero,Real.exp_zero,smul_eq_mul] at h
  linarith only [h]

private def crossoverCholeskyEndpointSecant : (k : ℕ)→ℝ×Y[k]→M[k+1]
  | 0 => fun p _ _ ↦ (p.2*dslope Real.exp 0 (p.1*p.2):ℝ)
  | k+1 => fun p ↦
    let e : Fin (k+1)⊕Fin 1≃Fin (k+2) := finSumFinEquiv
    let B := (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale p.1 k p.2.1)).2
    let D := p.2.2.1*dslope Real.exp 0 (p.1*p.2.2.1)
    (Matrix.fromBlocks (crossoverCholeskyEndpointSecant k (p.1,p.2.1)) 0
      (Matrix.replicateRow (Fin 1) (crossoverConjugateShearReadout p.2.2.2 ᵥ* B))
      ((D:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))).submatrix e.symm e.symm

private theorem continuous_crossoverCholeskyEndpointScale_joint (k : ℕ) :
    Continuous (fun p : ℝ×Y[k] ↦ crossoverCholeskyEndpointScale p.1 k p.2) := by
  induction k with
  | zero => exact continuous_fst.mul continuous_snd
  | succ k ih =>
    exact (ih.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((continuous_fst.mul continuous_snd.snd.fst).prodMk (continuous_fst.smul continuous_snd.snd.snd))

private theorem continuous_crossoverCholeskyEndpointSecant (k : ℕ) :
    Continuous (crossoverCholeskyEndpointSecant k) := by
  induction k with
  | zero =>
    exact continuous_matrix fun _ _ ↦ Complex.continuous_ofReal.comp
      (continuous_snd.mul (continuous_dslope_realExp_zero.comp (continuous_fst.mul continuous_snd)))
  | succ k ih =>
    let j := k+1
    let e : Fin j⊕Fin 1≃Fin (j+1) := finSumFinEquiv
    let A (p : ℝ×Y[k+1]) := crossoverCholeskyEndpointSecant k (p.1,p.2.1)
    let B (p : ℝ×Y[k+1]) := (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale p.1 k p.2.1)).2
    let u (p : ℝ×Y[k+1]) := crossoverConjugateShearReadout p.2.2.2
    let D (p : ℝ×Y[k+1]) := p.2.2.1*dslope Real.exp 0 (p.1*p.2.2.1)
    let C (p : ℝ×Y[k+1]) := Matrix.fromBlocks (A p) 0 (Matrix.replicateRow (Fin 1) (u p ᵥ* B p))
      ((D p:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))
    have hA : Continuous A := ih.comp (continuous_fst.prodMk continuous_snd.fst)
    have hB : Continuous B := continuous_snd.comp ((continuous_crossoverCholeskyStateFromEndpoints k).comp
      ((continuous_crossoverCholeskyEndpointScale_joint k).comp (continuous_fst.prodMk continuous_snd.fst)))
    have hU : Continuous u := continuous_crossoverConjugateShearReadout.comp continuous_snd.snd.snd
    have hD : Continuous D := continuous_snd.snd.fst.mul
      (continuous_dslope_realExp_zero.comp (continuous_fst.mul continuous_snd.snd.fst))
    have hC : Continuous C := by
      apply continuous_matrix
      intro i l
      rcases i with i|i <;> rcases l with l|l
      · exact hA.matrix_elem i l
      · exact continuous_const
      · exact (continuous_apply l).comp (hU.matrix_vecMul hB)
      · exact ((Complex.continuous_ofReal.comp hD).mul_const ((1:Matrix (Fin 1) (Fin 1) ℂ) i l))
    exact hC.matrix_submatrix e.symm e.symm

private theorem crossoverCholeskyEndpointSecant_zero (k : ℕ) (p : Y[k]) :
    crossoverCholeskyEndpointSecant k (0,p)=crossoverCholeskyEndpointTangent k p := by
  induction k with
  | zero =>
    ext i j
    change ((p*dslope Real.exp 0 (0*p):ℝ):ℂ)=(p:ℂ)
    rw [zero_mul,dslope_same,Real.deriv_exp,Real.exp_zero,mul_one]
  | succ k ih =>
    unfold crossoverCholeskyEndpointSecant crossoverCholeskyEndpointTangent
    rw [ih,crossoverCholeskyEndpointScale_zero,crossoverCholeskyStateFromEndpoints_zero]
    simp only [Matrix.vecMul_one,zero_mul,dslope_same,Real.deriv_exp,Real.exp_zero,mul_one]

theorem continuous_crossoverCholeskyEndpointTangent (k : ℕ) : Continuous (crossoverCholeskyEndpointTangent k) := by
  have hC : Continuous (fun _ : Y[k] ↦ (0:ℝ)) := continuous_const
  have h := (continuous_crossoverCholeskyEndpointSecant k).comp
    (hC.prodMk continuous_id)
  exact h.congr (crossoverCholeskyEndpointSecant_zero k)

private theorem crossoverCholeskyStateFromEndpoints_scaled_eq_secant (k : ℕ) (s : ℝ) (p : Y[k]) :
    (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p)).2=
      1+s • crossoverCholeskyEndpointSecant k (s,p) := by
  induction k with
  | zero =>
    ext i j
    have h : i=j := by
      apply Fin.ext
      have hi : i.val<1 := i.isLt
      have hj : j.val<1 := j.isLt
      omega
    subst j
    simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,Complex.real_smul]
    change (Real.exp (s*p):ℂ)=1+(s:ℂ)*((p*dslope Real.exp 0 (s*p):ℝ):ℂ)
    exact_mod_cast realExp_eq_add_scaled_dslope s p
  | succ k ih =>
    let j := k+1
    let e : Fin j⊕Fin 1≃Fin (j+1) := finSumFinEquiv
    let A := (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p.1)).2
    let u := crossoverConjugateShearReadout p.2.2
    let D := p.2.1*dslope Real.exp 0 (s*p.2.1)
    let B := crossoverTriangularRowMatrix j (A,s*p.2.1,crossoverConjugateShearReadout (s • p.2.2))
    let B' := Matrix.fromBlocks (crossoverCholeskyEndpointSecant k (s,p.1)) 0
      (Matrix.replicateRow (Fin 1) (u ᵥ* A)) ((D:ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ))
    have h : B=1+s • B' := by
      ext (i|i) (l|l)
      · have hA := congrArg (fun H : M[j] ↦ H i l) (ih p.1)
        simpa only [B,B',crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₁₁,Matrix.add_apply,Matrix.smul_apply,
          Matrix.one_apply,Sum.inl.injEq] using hA
      · simp [B,B',crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₁₂]
      · simp [B,B',crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₂₁,
          crossoverConjugateShearReadout_scaled,Matrix.smul_vecMul,Complex.real_smul,u]
      · have hEq : i=l := Subsingleton.elim _ _
        subst l
        simp only [B,B',crossoverTriangularRowMatrix,Matrix.fromBlocks_apply₂₂,Matrix.add_apply,
          Matrix.one_apply_eq,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,mul_one]
        exact_mod_cast realExp_eq_add_scaled_dslope s p.2.1
    change B.submatrix e.symm e.symm=1+s • B'.submatrix e.symm e.symm
    rw [h]
    change (1:Matrix (Fin j⊕Fin 1) (Fin j⊕Fin 1) ℂ).submatrix e.symm e.symm+
      s • B'.submatrix e.symm e.symm=1+s • B'.submatrix e.symm e.symm
    rw [Matrix.submatrix_one_equiv]

private def crossoverConeEndpointSecant (k : ℕ) (p : ℝ×Y[k]) : M[k+1] :=
  let D := crossoverCholeskyEndpointSecant k p
  D+Dᴴ+p.1 • (D*Dᴴ)

private theorem continuous_crossoverConeEndpointSecant (k : ℕ) : Continuous (crossoverConeEndpointSecant k) := by
  have hD := continuous_crossoverCholeskyEndpointSecant k
  exact (hD.add hD.matrix_conjTranspose).add
    (continuous_fst.smul (hD.matrix_mul hD.matrix_conjTranspose))

private theorem crossoverConeEndpointSecant_eq (k : ℕ) {s : ℝ} (hs : s≠0) (p : Y[k]) :
    crossoverConeEndpointSecant k (s,p)=s⁻¹ • (crossoverConeFromCholeskyTerminalState (k+1)
      (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale s k p))-1) := by
  let D := crossoverCholeskyEndpointSecant k (s,p)
  rw [crossoverConeFromCholeskyStateFromEndpoints_eq_gram,crossoverCholeskyStateFromEndpoints_scaled_eq_secant]
  change D+Dᴴ+s • (D*Dᴴ)=s⁻¹ • ((1+s • D)*(1+s • D)ᴴ-1)
  have h : (1+s • D)*(1+s • D)ᴴ=1+s • (D+Dᴴ+s • (D*Dᴴ)) := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,star_trivial,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [h,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs,one_smul]

theorem tendsto_crossoverFreeWeylConeTerminalLaw_smallTime (k : ℕ) :
    Tendsto (fun t : Set.Ioi (0:ℝ) ↦ (crossoverFreeWeylConeTerminalLaw t.2 k).map
      (fun A : M[k+1] ↦ (Real.sqrt (t:ℝ))⁻¹ • (A-1)))
    (Filter.comap Subtype.val (𝓝 (0:ℝ)))
      (𝓝 ((crossoverCholeskyFlatTerminalTangentLaw k).map
        (fun p ↦ crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ))) := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let Q (t : ℝ) := (crossoverFreeCholeskyTangentCoordinates v k t).map Prod.snd
  let H := crossoverConeEndpointSecant k
  let R (t : ℝ) := (Q t).map (fun p ↦ H (Real.sqrt t,p))
  have hH := continuous_crossoverConeEndpointSecant k
  have hH' : Continuous (fun p : ℝ×Y[k] ↦ H (Real.sqrt p.1,p.2)) :=
    hH.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd)
  have hR : Continuous R := (continuous_probabilityMeasure_map_family hH').comp
    (continuous_id.prodMk (continuous_crossoverFreeCholeskyNormalizedTerminalLaw v k))
  have hQ₀ : Q 0=crossoverCholeskyFlatTerminalTangentLaw k := by
    unfold Q
    rw [crossoverFreeCholeskyTangentCoordinates_zero]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,Measure.map_snd_prod,measure_univ,one_smul]
  have hR₀ : R 0=(crossoverCholeskyFlatTerminalTangentLaw k).map
      (fun p ↦ crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ) := by
    unfold R H crossoverConeEndpointSecant
    simp only [hQ₀,Real.sqrt_zero,crossoverCholeskyEndpointSecant_zero,zero_smul,add_zero]
  rw [← hR₀]
  refine (hR.tendsto 0 |>.comp tendsto_comap).congr ?_
  intro t
  rw [crossoverFreeWeylConeTerminalLaw_eq_scaled_tangent_coordinates t.2 k]
  let A (p : Y[k]) := crossoverConeFromCholeskyTerminalState (k+1)
    (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale (Real.sqrt (t:ℝ)) k p))
  let B (p : M[k+1]) := (Real.sqrt (t:ℝ))⁻¹ • (p-1)
  have hA : Measurable A := ((continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    ((continuous_crossoverCholeskyStateFromEndpoints k).comp
      (continuous_crossoverCholeskyEndpointScale (Real.sqrt (t:ℝ)) k))).measurable
  have hB' : Continuous (fun p : M[k+1] ↦ p-(1:M[k+1])) := continuous_id.sub continuous_const
  have hB : Measurable B := (hB'.const_smul (Real.sqrt (t:ℝ))⁻¹).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q t).map (fun p ↦ H (Real.sqrt (t:ℝ),p)):Measure M[k+1])=(((Q t).map A).map B:Measure M[k+1])
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hB hA]
  congr 1
  funext p
  exact crossoverConeEndpointSecant_eq k (Real.sqrt_pos.mpr t.2).ne' p

end NHBandPoisson
