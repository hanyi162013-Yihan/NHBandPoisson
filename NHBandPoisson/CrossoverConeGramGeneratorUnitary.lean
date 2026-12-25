module

public import NHBandPoisson.CrossoverConeGramFrobeniusBasis

/-! The Hessian contribution is the trace with respect to the
Hermitian Frobenius inner product. It is invariant under a change
of unitary factor in the starting positive matrix. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "J[" k "]" => Fin k × Fin k
local notation "E[" k "]" => EuclideanSpace ℝ J[k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

private theorem sum_bilinear_apply_eq_of_orthonormalBasis
    {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E) :
    (∑ i, B (a i) (a i)) = ∑ j, B (b j) (b j) := by
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, B x (a i) • a i
      map_add' := by intro x y; simp only [map_add,LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro c x; simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul,
        RingHom.id_apply] }
  have hTrace (x : E) : ⟪x,T x⟫_ℝ = B x x := by
    change ⟪x,∑ i, B x (a i) • a i⟫_ℝ = _
    simp only [inner_sum,real_inner_smul_right]
    calc
      _ = (B x) (∑ i, ⟪a i,x⟫_ℝ • a i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,real_inner_comm x (a i),mul_comm]
      _ = _ := by rw [a.sum_repr']
  have ha := LinearMap.trace_eq_sum_inner T a
  have hb := LinearMap.trace_eq_sum_inner T b
  simpa only [hTrace] using ha.symm.trans hb

set_option maxHeartbeats 2000000 in
theorem sum_crossoverConeGramAxis_bilinear_mul_unitary {k : ℕ} (A : M[k])
    (U : ComplexUnitary (Fin k)) (H : M[k] →L[ℝ] M[k] →L[ℝ] ℝ) :
    let V (B : M[k]) (d : K[k]) := crossoverConeFactorCongruence B (crossoverConeGramAxisDirection d)
    (∑ d, H (V (A*U.val) d) (V (A*U.val) d)) = ∑ d, H (V A d) (V A d) := by
  intro V
  let e := ginibreHermitianRealIndex k
  let a := EuclideanSpace.basisFun (J[k]) ℝ
  let U₀ := crossoverCompactConjugationIsometry U
  let G : E[k] →L[ℝ] M[k] := (crossoverConeFactorCongruence A).comp
    ((crossoverCompactFrobeniusCoordinates k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J[k] ↦ ℝ)).toContinuousLinearMap)
  let B : E[k] →ₗ[ℝ] E[k] →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (H (G x)).toLinearMap.comp G.toLinearMap
      map_add' := by
        intro x y
        ext z
        change H (G (x+y)) (G z) = H (G x) (G z) + H (G y) (G z)
        rw [map_add,map_add,_root_.add_apply]
      map_smul' := by
        intro c x
        ext z
        change H (G (c • x)) (G z) = c • H (G x) (G z)
        rw [map_smul,map_smul,_root_.smul_apply] }
  have hAxis (d : K[k]) : crossoverCompactFrobeniusCoordinates k (a (e d)).ofLp =
      crossoverConeGramAxisDirection d := by
    rw [crossoverConeGramAxisDirection_eq_compactBasis]
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hA (d : K[k]) : G (a (e d)) = V A d := by
    change crossoverConeFactorCongruence A (crossoverCompactFrobeniusCoordinates k (a (e d)).ofLp) = _
    rw [hAxis]
  have hU (d : K[k]) : G (U₀ (a (e d))) = V (A*U.val) d := by
    change crossoverConeFactorCongruence A (crossoverCompactFrobeniusCoordinates k
      (crossoverCompactConjugationLinearMap U (a (e d))).ofLp) = _
    rw [crossoverCompactConjugationLinearMap_readout,hAxis]
    change (A * ((U.val * crossoverConeGramAxisDirection d) * U.valᴴ)) * Aᴴ =
      (((A*U.val) * crossoverConeGramAxisDirection d) * (A*U.val)ᴴ)
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hSum := sum_bilinear_apply_eq_of_orthonormalBasis B (a.map U₀) a
  calc
    _ = ∑ p, B ((a.map U₀) p) ((a.map U₀) p) := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro d _
      change H (V (A*U.val) d) (V (A*U.val) d) = H (G (U₀ (a (e d)))) (G (U₀ (a (e d))))
      rw [hU]
    _ = ∑ p, B (a p) (a p) := hSum
    _ = _ := by
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro d _
      change H (G (a (e d))) (G (a (e d))) = _
      rw [hA]

def crossoverConeMatrixGeneratorAtFactor {k : ℕ} (A : M[k]) (g : M[k] → ℝ) : ℝ :=
  let P := A*Aᴴ
  let V (d : K[k]) := crossoverConeFactorCongruence A (crossoverConeGramAxisDirection d)
  (1/2:ℝ) * (∑ d, fderiv ℝ (fderiv ℝ g) P (V d) (V d)) + ((k:ℝ)/2) * fderiv ℝ g P P

theorem crossoverConeMatrixGeneratorAtFactor_mul_unitary {k : ℕ} (A : M[k])
    (U : ComplexUnitary (Fin k)) (g : M[k] → ℝ) :
    crossoverConeMatrixGeneratorAtFactor (A*U.val) g = crossoverConeMatrixGeneratorAtFactor A g := by
  have hU : U.val*U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hP : (A*U.val)*(A*U.val)ᴴ = A*Aᴴ := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A U.val U.valᴴ,hU,Matrix.mul_one]
  unfold crossoverConeMatrixGeneratorAtFactor
  dsimp only
  rw [hP,sum_crossoverConeGramAxis_bilinear_mul_unitary]

theorem crossoverConeMatrixGeneratorAtFactor_eq_of_gram_eq {k : ℕ} {A B : M[k]}
    (hA : IsUnit A) (hAB : A*Aᴴ = B*Bᴴ) (g : M[k] → ℝ) :
    crossoverConeMatrixGeneratorAtFactor A g = crossoverConeMatrixGeneratorAtFactor B g := by
  obtain ⟨a,rfl⟩ := hA
  let R : M[k] := ((a⁻¹ : M[k]ˣ) : M[k])
  let Q : M[k] := R * B
  have hQ : Q*Qᴴ = 1 := by
    unfold Q
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (R*(B*Bᴴ))*Rᴴ := by simp only [Matrix.mul_assoc]
      _ = (R*a)*((a:M[k])ᴴ*Rᴴ) := by rw [← hAB]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← Matrix.conjTranspose_mul]
        have hRa : R * (a:M[k]) = 1 := a.inv_mul
        rw [hRa,Matrix.conjTranspose_one,Matrix.one_mul]
  let U : ComplexUnitary (Fin k) := ⟨Q,Matrix.mem_unitaryGroup_iff.mpr hQ⟩
  have hU : (a : M[k])*U.val = B := by
    exact a.mul_inv_cancel_left B
  rw [← hU,crossoverConeMatrixGeneratorAtFactor_mul_unitary]

end NHBandPoisson
