module

public import NHBandPoisson.JointPhaseDetWeight
public import Mathlib.Tactic.Module

/-! The actual projected Gaussian determinant prefactor has degree at
most twelve along any vertex contraction of the path phase variables. -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem exists_pathPhaseDetWeight_vertexPolynomial (W : ℕ) (σ : ℝ≥0) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (w : Fin (n+1) → ℂ) (j : Fin (n+1)) (hw : ‖w j‖≤1) :
    ∃ c : Fin 13 → ℂ, ∀ s∈Icc (0:ℝ) 1,
      vectorPolynomialEval c (s:ℂ)=(pathPhaseDetWeight W σ u t z A (Function.update w j ((s:ℂ)*w j)):ℂ) := by
  let M (x : PathPhaseNoiseSample W n) := pathPhaseLiftMatrix W A+(-z) • pathPhaseOtherVertexMean W u t w j+
    pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)
  let sp := pathPhaseSpecialVector W j
  let qL := pathPhaseProjectedCornerVector W u j
  let qR := pathPhaseProjectedCornerVector W t j
  let a := (z*conj (w j)) • sp
  let U : Fin 2 → PathPhaseSite W n → ℂ := ![(-z) • qL,(-z) • sp]
  let V : Fin 2 → PathPhaseSite W n → ℂ := ![sp,qR]
  have hDet (s r : ℝ) (x : PathPhaseNoiseSample W n) :
      rankThreeRadialDet (M x) a sp U V s r=
      (pathPhaseVertexTestMean W u t z A w j s r+pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)).det := by
    unfold rankThreeRadialDet
    congr 1
    rw [Fin.sum_univ_two]
    simp only [U,V,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.smul_vecMulVec,
      M,a,pathPhaseVertexTestMean,pathPhaseVertexMean,map_mul,Complex.conj_ofReal]
    change
      pathPhaseLiftMatrix W A+(-z) • pathPhaseOtherVertexMean W u t w j+
        pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)+
        ((r:ℂ) • ((-z) • pathPhaseVertexColumn W u j)+(r:ℂ) • ((-z) • pathPhaseVertexRow W t j))+
        (s:ℂ) • ((z*conj (w j)) • pathPhaseVertexDiagonal W j)=_
    module
  have hQ : ‖w j‖^2≤1 := by
    nlinarith [mul_nonneg (norm_nonneg (w j)) (sub_nonneg.mpr hw)]
  obtain ⟨c,hc⟩ := exists_rankThreeRadialDet_meanFourthPolynomial (pathPhaseNoiseLaw W n σ) M a sp U V hQ
    (fun s r ↦ by simpa only [hDet] using
      integrable_det_pow_pathPhaseProjectNoise σ u t (pathPhaseVertexTestMean W u t z A w j s r) 4)
    (fun s r ↦ by simpa only [hDet] using
      integral_det_fourth_pathPhaseVertexTestMean_even (W := W) σ u t z A w j s r)
  refine ⟨c,fun s hs ↦ ?_⟩
  rw [hc s hs]
  simp only [hDet,pathPhaseVertexTestMean_radial,pathPhaseDetWeight]

end NHBandPoisson
