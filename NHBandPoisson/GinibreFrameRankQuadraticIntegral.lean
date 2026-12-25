module

public import NHBandPoisson.GinibreFrameConditionalRowIntegral

/-! The exact quadratic Haar integral advances one rank by an additive
diagonal factor and a conditioned Gaussian shear-row integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix I I ℂ
local notation "V" => (Fin n → I → ℂ)

theorem ginibreFrameClosedQuadratic_rank_step (q : ℝ) (a : Fin n → ℝ)
    (x : Fin n → X) (w : V) :
    ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w)) =
      ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates x) +
        quadraticRingEnergy q (fun j ↦ 2*ginibreFrameClosingRowLogDiagonal a j) +
          ginibreCyclicShearRowEnergy q (ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w)) := by
  let y := ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w)
  let r := fun i : J ↦ hermitianLastCoordinateSplitEquiv k (y i)
  obtain ⟨z,hz⟩ := surjective_ginibreFrameClosingUpperRowShift a x w
  have hY : ginibreFrameExtendClosedRow a x z=y := by
    rw [ginibreFrameExtendClosedRow_eq_close,hz]
    rfl
  have hR (j : J) : (r j).1=2*ginibreFrameClosingRowLogDiagonal a j ∧
      (r j).2.2=ginibreFrameCloseCoordinates x j := by
    unfold r
    rw [← hY,ginibreFrameExtendClosedRow,MeasurableEquiv.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  have h := ginibrePositiveFrameQuadratic_splitLast q y
  change ginibrePositiveFrameQuadratic q y =
    ginibrePositiveFrameQuadratic q (fun j ↦ (r j).2.2) +
      quadraticRingEnergy q (fun j ↦ (r j).1) +
        ginibreCyclicShearRowEnergy q (ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w)) at h
  rw [show (fun j ↦ (r j).2.2)=ginibreFrameCloseCoordinates x from funext fun j ↦ (hR j).2,
    show (fun j ↦ (r j).1)=_ from funext fun j ↦ (hR j).1] at h
  exact h

def ginibreFrameQuadraticHaarWeight {k : ℕ} (q W : ℝ)
    (x : Fin n → HermitianMatrixCoordinates k) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i))*
    Real.exp (-W*ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates x)))

theorem ginibreFrameQuadraticHaarWeight_rank_step (q W : ℝ) (a : Fin n → ℝ)
    (x : Fin n → X) (w : V) :
    let E := ginibreFrameClosingRowWeight a x
    let u := ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w)
    ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w)=
      ginibreFrameQuadraticHaarWeight q W x *
        ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q (fun j ↦
          2*ginibreFrameClosingRowLogDiagonal a j))) *
        ENNReal.ofReal ((Complex.normSq (E (Fin.last n)).det)⁻¹*
          Real.exp (-W*ginibreCyclicShearRowEnergy q u)) := by
  intro E u
  have hH := exp_sum_ginibreFrameHaarLogDensity_rank_step a x w (E (Fin.last n))
    (ginibreFrameClosingRowWeight_lower_and_diag a x _).1 (ginibreFrameClosingRowWeight_diag_last a x)
  unfold ginibreFrameQuadraticHaarWeight
  rw [show Real.exp (∑ i, ginibreFrameHaarLogDensity (ginibreFrameRankAssemble x a w i)) = _
    from hH,ginibreFrameClosedQuadratic_rank_step]
  simp only [← ENNReal.ofReal_mul (by positivity : 0≤Real.exp
      (∑ i, ginibreFrameHaarLogDensity (x i))*Real.exp
        (-W*ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates x)))]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mul_add,Real.exp_add]
  ring

theorem lintegral_ginibreFrameQuadraticHaarWeight_rank_step {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (a : Fin n → ℝ) (x : Fin n → X) {f : V → ℝ≥0∞} (hf : Measurable f) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let Q := gaussianConstraintCovariance (ginibreFrameReindexedRowCovariance K)
      (ginibreFrameClosingGaussianConstraint a x)
    let C := ginibreFrameConditionalRowCovariance K a x
    let R := ginibreComplexRowRealificationEquiv n k
    (∫⁻ w, ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w)*f w)=
      ginibreFrameQuadraticHaarWeight q W x *
        ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q (fun j ↦
          2*ginibreFrameClosingRowLogDiagonal a j))) *
        (ENNReal.ofReal (gaussianProperComplexDensity Q 0/gaussianProperComplexDensity (K ⊗ₖ (1:M)) 0)*
          ∫⁻ v, f (R.symm v) ∂gaussianProperComplex C) := by
  intro K Q C R
  let D := ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q (fun j ↦
    2*ginibreFrameClosingRowLogDiagonal a j)))
  let P := ginibreFrameQuadraticHaarWeight q W x * D
  have hP : P≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hStep (w : V) :
      ginibreFrameQuadraticHaarWeight q W (ginibreFrameRankAssemble x a w) =
        P*ENNReal.ofReal ((Complex.normSq (ginibreFrameClosingRowWeight a x (Fin.last n)).det)⁻¹*
          Real.exp (-W*ginibreCyclicShearRowEnergy q
            (ginibreComplexVectorRealification (ginibreFrameClosedShearRow a x w)))) :=
    ginibreFrameQuadraticHaarWeight_rank_step q W a x w
  simp_rw [hStep,mul_assoc]
  rw [lintegral_const_mul' _ _ hP,
    lintegral_ginibreFrameClosedShearRow_eq_conditional hq hδ hδ' hBulk hW a x hf]
  simp only [P,D,mul_assoc]
  rfl

end NHBandPoisson
