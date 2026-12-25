module

public import NHBandPoisson.JointPhaseDetWeight

/-! The path determinant prefactor evaluated on an edge coordinate
contraction is a polynomial of degree at most four. -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem pathPhaseLiftMatrix_add (W : ℕ) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseLiftMatrix W (A+B)=pathPhaseLiftMatrix W A+pathPhaseLiftMatrix W B := by
  ext p q
  by_cases h : p.2=0 ∧ q.2=0 <;> simp [pathPhaseLiftMatrix,h]

theorem pathPhaseLiftMatrix_smul (W : ℕ) (c : ℂ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pathPhaseLiftMatrix W (c • A)=c • pathPhaseLiftMatrix W A := by
  ext p q
  by_cases h : p.2=0 ∧ q.2=0 <;> simp [pathPhaseLiftMatrix,h]

theorem exists_pathPhaseDetWeight_amplitudePolynomial (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (a b w : Fin (n+1) → ℂ) :
    ∃ c : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1,
      vectorPolynomialEval c (s:ℂ)=
        (pathPhaseDetWeight W σ u t z (A+(s:ℂ) • Matrix.vecMulVec a b) w:ℂ) := by
  let M := pathPhaseLiftMatrix W A+(-z) • pathPhaseTransverseMean W u t w
  let H (x : PathPhaseNoiseSample W n) := pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)
  let B := Matrix.vecMulVec (pathPhaseLiftVector W a) (pathPhaseLiftVector W b)
  have hInt (s : ℝ) : Integrable (fun x ↦ ‖(M+H x+(s:ℂ) • B).det‖^4) (pathPhaseNoiseLaw W n σ) := by
    have h (x : PathPhaseNoiseSample W n) : M+H x+(s:ℂ) • B=M+(s:ℂ) • B+H x := add_right_comm _ _ _
    simp only [h]
    exact integrable_det_pow_pathPhaseProjectNoise σ u t (M+(s:ℂ) • B) 4
  obtain ⟨c,hc⟩ := exists_rankOneAffineDet_meanFourthPolynomial (pathPhaseNoiseLaw W n σ)
    (fun x ↦ M+H x) (pathPhaseLiftVector W a) (pathPhaseLiftVector W b) hInt
  refine ⟨c,fun s hs ↦ ?_⟩
  rw [hc s hs]
  unfold pathPhaseDetWeight
  simp only [pathPhaseLiftMatrix_add,pathPhaseLiftMatrix_smul,pathPhaseLiftMatrix_vecMulVec]
  have h (x : PathPhaseNoiseSample W n) :
      M+H x+(s:ℂ) • B=
        (pathPhaseLiftMatrix W A+(s:ℂ) • B+(-z) • pathPhaseTransverseMean W u t w)+H x := by
    dsimp only [M]
    abel
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun x ↦ by
    change ‖(M+H x+(s:ℂ) • B).det‖^4=‖(pathPhaseLiftMatrix W A+(s:ℂ) • B+
      (-z) • pathPhaseTransverseMean W u t w+H x).det‖^4
    rw [h x]))

theorem pathAmplitudeExpansion_update (u t : Fin (n+1) → ℝ)
    (y : Fin n → ℂ) (e : Fin n) (a : ℂ) :
    pathAmplitudeExpansion u t (Function.update y e a)=
      (∑ f∈Finset.univ.erase e, y f • pathNormalizedAmplitudeEdge u t f)+a • pathNormalizedAmplitudeEdge u t e := by
  unfold pathAmplitudeExpansion
  let F (f : Fin n) := Function.update y e a f • pathNormalizedAmplitudeEdge u t f
  change (∑ f, F f)=_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),show F e=a • pathNormalizedAmplitudeEdge u t e by simp [F]]
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  simp only [F,Function.update_of_ne (Finset.mem_erase.mp hf).1]

theorem exists_pathPhaseDetWeight_edgePolynomial (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (y : Fin n → ℂ) (w : Fin (n+1) → ℂ) (e : Fin n) :
    ∃ c : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1, vectorPolynomialEval c (s:ℂ)=
      (pathPhaseDetWeight W σ u t z
        (A+pathAmplitudeExpansion u t (Function.update y e ((s:ℂ)*y e))) w:ℂ) := by
  let B := A+∑ f∈Finset.univ.erase e, y f • pathNormalizedAmplitudeEdge u t f
  let U := fun i ↦ pathPhaseLeftEdgeVector u e i/(Real.sqrt (pathAmplitudeEdgeNormSq u t e):ℂ)
  let a := y e • U
  let b := pathPhaseLeftEdgeVector t e
  obtain ⟨c,hc⟩ := exists_pathPhaseDetWeight_amplitudePolynomial W σ u t z B a b w
  refine ⟨c,fun s hs ↦ ?_⟩
  rw [hc s hs,pathAmplitudeExpansion_update,pathNormalizedAmplitudeEdge_eq_vecMulVec]
  simp only [a,b,Matrix.smul_vecMulVec,smul_smul,B,add_assoc,U]

end NHBandPoisson
