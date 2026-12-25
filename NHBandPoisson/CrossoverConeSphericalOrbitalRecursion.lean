module

public import NHBandPoisson.CrossoverConePrincipalPower
public import NHBandPoisson.GinibreOrbitalRealHCIZ

/-! Averaging the powers of the Cholesky pivots over a unitary orbit
reduces to an integral over the interlacing spectrum of the leading corner. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => Fin k → ℝ

def crossoverConePrincipalOrbitalMatrix {k : ℕ} (a : V[k]) (u : U[k]) : M[k] :=
  u.valᴴ*Matrix.diagonal (fun i ↦ (a i : ℂ))*u.val

theorem continuous_crossoverConePrincipalOrbitalMatrix {k : ℕ} :
    Continuous (fun p : V[k] × U[k] ↦ crossoverConePrincipalOrbitalMatrix p.1 p.2) := by
  have hU : Continuous (fun p : V[k] × U[k] ↦ p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hD : Continuous (fun p : V[k] × U[k] ↦ Matrix.diagonal (fun i ↦ (p.1 i : ℂ))) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_const
  exact (hU.matrix_conjTranspose.matrix_mul hD).matrix_mul hU

theorem crossoverConePrincipalOrbitalMatrix_posDef {k : ℕ} {a : V[k]} (ha : ∀ i, 0<a i) (u : U[k]) :
    (crossoverConePrincipalOrbitalMatrix a u).PosDef := by
  have hD : (Matrix.diagonal (fun i ↦ (a i:ℂ))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ Complex.pos_iff.mpr ⟨ha i,rfl⟩
  exact hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := u)))

def crossoverConePrincipalOrbitalIntegral {k : ℕ} (a s : V[k]) : ℝ :=
  ∫ u : U[k], crossoverConePrincipalPower s (crossoverConePrincipalOrbitalMatrix a u)
    ∂complexUnitaryHaar (Fin k)

theorem crossoverConePrincipalOrbitalIntegral_nonneg {k : ℕ} (a s : V[k]) :
    0 ≤ crossoverConePrincipalOrbitalIntegral a s :=
  integral_nonneg fun _ ↦ (crossoverConePrincipalPower_pos _ _).le

theorem measurable_crossoverConePrincipalOrbitalIntegral {k : ℕ} (s : V[k]) :
    Measurable (fun a : V[k] ↦ crossoverConePrincipalOrbitalIntegral a s) :=
  ((measurable_crossoverConePrincipalPower s).comp
    (continuous_crossoverConePrincipalOrbitalMatrix (k := k)).measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem crossoverConePrincipalOrbitalMatrix_reindex {n : ℕ} (a : V[n+1])
    (u : ComplexUnitary (Fin n ⊕ Fin 1)) :
    crossoverConePrincipalOrbitalMatrix a (ginibreUnitaryReindex finSumFinEquiv u) =
      (ginibreOrbitalCornerFull a u).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let D : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
    Matrix.diagonal (fun i ↦ (a (e i) : ℂ))
  have hD : D.submatrix e.symm e.symm = Matrix.diagonal (fun i ↦ (a i : ℂ)) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [D]
    · simp [D,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ (e.symm.injective.ne hij)]
  change ((u.val.submatrix e.symm e.symm)ᴴ * Matrix.diagonal (fun i ↦ (a i : ℂ))) *
    u.val.submatrix e.symm e.symm = (u.valᴴ*D*u.val).submatrix e.symm e.symm
  rw [← hD,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ e.symm _,Matrix.submatrix_mul_equiv _ _ _ e.symm _]

private theorem crossoverConeLeadingCorner_reindex {n : ℕ}
    (Q : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ) :
    crossoverConeLeadingCorner (Q.submatrix (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)).symm
      (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)).symm) = Q.toBlocks₁₁ := by
  ext i j
  simp only [crossoverConeLeadingCorner,Matrix.submatrix_apply,finSumFinEquiv_symm_apply_castSucc,
    Matrix.toBlocks₁₁,Matrix.of_apply]

private theorem log_det_crossoverConePrincipalOrbitalMatrix {k : ℕ} (a : V[k])
    (ha : ∀ i, 0<a i) (u : U[k]) :
    Real.log (crossoverConePrincipalOrbitalMatrix a u).det.re = ∑ i, Real.log (a i) := by
  have hD : (crossoverConePrincipalOrbitalMatrix a u).det = ((∏ i, a i : ℝ) : ℂ) := by
    unfold crossoverConePrincipalOrbitalMatrix
    rw [Matrix.det_mul_comm,← Matrix.mul_assoc,complexUnitary_mul_conjTranspose,
      Matrix.one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
  rw [hD,Complex.ofReal_re,Real.log_prod (fun i _ ↦ (ha i).ne')]

private theorem integral_crossoverConePrincipalPower_rightAverage {n : ℕ} (a s : V[n+1])
    (ha : ∀ i, 0<a i) (u : ComplexUnitary (Fin n ⊕ Fin 1))
    (b : V[n]) (q : U[n])
    (hq : ginibreOrbitalCorner a u = q.val*Matrix.diagonal (fun i ↦ (b i:ℂ))*q.valᴴ) :
    (∫ v : U[n], crossoverConePrincipalPower s
      (crossoverConePrincipalOrbitalMatrix a
        (ginibreUnitaryReindex finSumFinEquiv (u*ginibreOrbitalBlockUnitary v)))
      ∂complexUnitaryHaar (Fin n)) =
      Real.exp (s (Fin.last n)*(∑ i, Real.log (a i))) *
        crossoverConePrincipalOrbitalIntegral b (fun i ↦ s i.castSucc-s (Fin.last n)) := by
  let G (v : U[n]) := crossoverConePrincipalPower (fun i : Fin n ↦ s i.castSucc-s (Fin.last n))
    (crossoverConePrincipalOrbitalMatrix b v)
  have hCorner (v : U[n]) :
      crossoverConeLeadingCorner (crossoverConePrincipalOrbitalMatrix a
        (ginibreUnitaryReindex finSumFinEquiv (u*ginibreOrbitalBlockUnitary v))) =
      crossoverConePrincipalOrbitalMatrix b (q⁻¹*v) := by
    rw [crossoverConePrincipalOrbitalMatrix_reindex,crossoverConeLeadingCorner_reindex]
    have hFull : ginibreOrbitalCornerFull a (u*ginibreOrbitalBlockUnitary v) =
        (ginibreOrbitalBlockUnitary v).valᴴ * ginibreOrbitalCornerFull a u * (ginibreOrbitalBlockUnitary v).val := by
      let D := Matrix.diagonal (fun i : Fin n ⊕ Fin 1 ↦ (a (finSumFinEquiv i) : ℂ))
      let W := (ginibreOrbitalBlockUnitary v).val
      change (u.val*W)ᴴ*D*(u.val*W) = Wᴴ*(u.valᴴ*D*u.val)*W
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [hFull,ginibreOrbitalBlockUnitary_conj_blocks,Matrix.toBlocks_fromBlocks₁₁]
    change v.valᴴ * ginibreOrbitalCorner a u * v.val =
      (q.valᴴ*v.val)ᴴ * Matrix.diagonal (fun i ↦ (b i:ℂ)) * (q.valᴴ*v.val)
    rw [hq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp_rw [crossoverConePrincipalPower_succ s,log_det_crossoverConePrincipalOrbitalMatrix a ha,hCorner]
  rw [integral_const_mul]
  exact congrArg (Real.exp (s (Fin.last n)*∑ i, Real.log (a i))*·) (integral_mul_left_eq_self G q⁻¹)

set_option maxHeartbeats 5800000 in
theorem crossoverConePrincipalOrbitalIntegral_recursion {n : ℕ} (a s : V[n+1])
    (ha : StrictMono a) (ha₀ : ∀ i, 0<a i) :
    crossoverConePrincipalOrbitalIntegral a s =
      Real.exp (s (Fin.last n)*(∑ i, Real.log (a i))) *
        ((n.factorial:ℝ) * ∫ b in ginibreInterlaceDomain a,
          ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det) *
          crossoverConePrincipalOrbitalIntegral b (fun i ↦ s i.castSucc-s (Fin.last n))) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let P (u : U[n+1]) := crossoverConePrincipalOrbitalMatrix a u
  let f (u : U[n+1]) := crossoverConePrincipalPower s (P u)
  let g (u : ComplexUnitary (Fin n ⊕ Fin 1)) := f (ginibreUnitaryReindex e u)
  let C := Real.exp (s (Fin.last n)*(∑ i, Real.log (a i)))
  let F (b : V[n]) := crossoverConePrincipalOrbitalIntegral b (fun i ↦ s i.castSucc-s (Fin.last n))
  let p (u : ComplexUnitary (Fin n ⊕ Fin 1)) :=
    ginibreInterlaceRoots a ha (ginibreOrbitalCornerWeightChart u)
  have hP : Continuous P := continuous_crossoverConePrincipalOrbitalMatrix.comp
    (continuous_const.prodMk continuous_id)
  have hf : Continuous f := (continuousOn_crossoverConePrincipalPower s).comp_continuous hP
    (fun u ↦ crossoverConePrincipalOrbitalMatrix_posDef ha₀ u)
  have hg : Continuous g := hf.comp (continuous_ginibreUnitaryReindex e)
  change (∫ u, f u ∂complexUnitaryHaar (Fin (n+1))) =
    C*((n.factorial:ℝ)*∫ b in ginibreInterlaceDomain a,
      ((Matrix.vandermonde b).det/(Matrix.vandermonde a).det)*F b)
  have hE := measurePreserving_ginibreUnitaryReindex e
  rw [← hE.map_eq,integral_map hE.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ u, g u ∂complexUnitaryHaar (Fin n ⊕ Fin 1)) = _
  rw [integral_ginibreOrbitalRightAverage g hg]
  have hEq : (fun u ↦ ∫ v, g (u*ginibreOrbitalBlockUnitary v) ∂complexUnitaryHaar (Fin n)) =ᵐ[
      complexUnitaryHaar (Fin n ⊕ Fin 1)] (fun u ↦ C*F (p u)) := by
    filter_upwards [ae_ginibreOrbitalCornerWeightChart_mem] with u hu
    obtain ⟨q,hq⟩ := ginibreOrbitalCorner_diagonalization a ha u hu
    exact integral_crossoverConePrincipalPower_rightAverage a s ha₀ u (p u) q hq
  rw [integral_congr_ae hEq,integral_const_mul]
  have hF : Measurable F := measurable_crossoverConePrincipalOrbitalIntegral _
  exact congrArg (C*·) (integral_ginibreOrbitalCornerRoots a ha hF
    (fun b ↦ crossoverConePrincipalOrbitalIntegral_nonneg b _))

end NHBandPoisson
