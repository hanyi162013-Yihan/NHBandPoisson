module

public import NHBandPoisson.CrossoverConeGramGeneratorUnitary
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing

/-! The principal covariance acts by (Y \mapsto PYP) in the
Hermitian trace pairing, and the full generator is congruence-equivariant. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem sum_crossoverConeGramAxis_trace_covariance {k : ℕ} (A X Y : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    let P := A*Aᴴ
    let V (d : K[k]) := crossoverConeFactorCongruence A (crossoverConeGramAxisDirection d)
    (∑ d, (X*V d).trace.re * (Y*V d).trace.re) = (X*P*Y*P).trace.re := by
  intro P V
  let C (Z : M[k]) := Aᴴ*Z*A
  have hC {Z : M[k]} (hZ : Z.IsHermitian) : (C Z).IsHermitian := by
    change (Aᴴ*Z*A)ᴴ = Aᴴ*Z*A
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hZ.eq,Matrix.mul_assoc]
  have hTrace (Z : M[k]) (d : K[k]) :
      (Z*V d).trace.re = (crossoverCompactHermitianBasis k (ginibreHermitianRealIndex k d) * C Z).trace.re := by
    let J := crossoverConeGramAxisDirection d
    rw [← crossoverConeGramAxisDirection_eq_compactBasis]
    change (Z*((A*J)*Aᴴ)).trace.re = (J*(Aᴴ*Z*A)).trace.re
    congr 1
    calc
      _ = (((Z*A)*J)*Aᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ*((Z*A)*J)).trace := Matrix.trace_mul_comm _ _
      _ = ((Aᴴ*Z*A)*J).trace := by simp only [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  simp_rw [hTrace,trace_re_crossoverCompactHermitianBasis_mul (C X) (hC hX),
    trace_re_crossoverCompactHermitianBasis_mul (C Y) (hC hY)]
  let F (d : Fin k × Fin k) := crossoverCompactFrobeniusReadout k (C X) d *
    crossoverCompactFrobeniusReadout k (C Y) d
  change (∑ d, F (ginibreHermitianRealIndex k d)) = _
  rw [(ginibreHermitianRealIndex k).sum_comp F]
  unfold F
  rw [← trace_re_crossoverCompactFrobeniusCoordinates_mul,
    crossoverCompactFrobeniusCoordinates_readout k (C X) (hC hX),
    crossoverCompactFrobeniusCoordinates_readout k (C Y) (hC hY)]
  congr 1
  calc
    _ = (Aᴴ * (X*P*Y*A)).trace := by simp only [C,P,Matrix.mul_assoc]
    _ = ((X*P*Y*A)*Aᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [P,Matrix.mul_assoc]

theorem crossoverConeMatrixGeneratorAtFactor_congruence {k : ℕ} (A B : M[k])
    (g : M[k] → ℝ) (hg : ContDiff ℝ 3 g) :
    crossoverConeMatrixGeneratorAtFactor A (g ∘ crossoverConeFactorCongruence B) =
      crossoverConeMatrixGeneratorAtFactor (B*A) g := by
  let L := crossoverConeFactorCongruence B
  let Q := crossoverConeFactorCongruence A
  have hCongr (X : M[k]) : L (Q X) = crossoverConeFactorCongruence (B*A) X := by
    change (B*((A*X)*Aᴴ))*Bᴴ = ((B*A)*X)*(B*A)ᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hGram : L (A*Aᴴ) = (B*A)*(B*A)ᴴ := by
    have h := hCongr 1
    change (B*((A*1)*Aᴴ))*Bᴴ = ((B*A)*1)*(B*A)ᴴ at h
    change (B*(A*Aᴴ))*Bᴴ = _
    simpa only [mul_one] using h
  have hFirst (X V : M[k]) :
      fderiv ℝ (g ∘ L) X V = fderiv ℝ g (L X) (L V) := by
    exact congrArg (fun f : M[k] →L[ℝ] ℝ ↦ f V)
      (((hg.differentiable (by norm_num) (L X)).hasFDerivAt.comp X L.hasFDerivAt).fderiv)
  have hSecond (X V W : M[k]) :
      fderiv ℝ (fderiv ℝ (g ∘ L)) X V W = fderiv ℝ (fderiv ℝ g) (L X) (L V) (L W) := by
    calc
      _ = iteratedFDeriv ℝ 2 (g ∘ L) X ![V,W] := by rw [iteratedFDeriv_two_apply]; rfl
      _ = iteratedFDeriv ℝ 2 g (L X) (fun j ↦ L (![V,W] j)) := by
        have h := L.iteratedFDeriv_comp_right hg X (i := 2) (by norm_num)
        exact congrArg (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ M[k]) ℝ ↦ H ![V,W]) h
      _ = _ := by rw [iteratedFDeriv_two_apply]; rfl
  change (1/2:ℝ)*(∑ d : K[k], fderiv ℝ (fderiv ℝ (g ∘ L)) (A*Aᴴ)
      (Q (crossoverConeGramAxisDirection d)) (Q (crossoverConeGramAxisDirection d))) +
      ((k:ℝ)/2)*fderiv ℝ (g ∘ L) (A*Aᴴ) (A*Aᴴ) = _
  simp_rw [hFirst,hSecond,hGram,hCongr]
  rfl

end NHBandPoisson
