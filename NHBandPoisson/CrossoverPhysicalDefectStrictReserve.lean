module

public import NHBandPoisson.CrossoverPhysicalSpatialDefectSchur
public import NHBandPoisson.GinibreActualFrameLinearTrace

/-! The normalized physical frame supplies a polynomial height bound
without any retained-frame restriction. The strict Schur pin can then
absorb the residual quadratic reserve on every positive defect sector. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => FlagLowerEntry (k+1)
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem norm_ginibreFramePhysicalPrefix_le_normalized_mass (x : X) (i : J) :
    ‖ginibreFramePhysicalPrefix x i‖ ≤ Real.sqrt ((l+1:ℝ)*(k+1:ℝ)) := by
  let H := ginibreFramePhysicalPrefix x
  have hSum : ∑ j, ginibreComplexFrobeniusSq (H j) = (l+1:ℝ)*(k+1:ℝ) := by
    have h := congrArg (fun A : M => A.trace.re) (sum_ginibreFramePhysicalSiteMass x)
    change (∑ j, H j*(H j)ᴴ).trace.re = (((l+1:ℝ):ℂ) • (1:M)).trace.re at h
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re] at h
    simpa only [← ginibreComplexFrobeniusSq_adj (H _),ginibreComplexFrobeniusSq_eq_trace_re,
      Matrix.conjTranspose_conjTranspose] using h
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  refine (sq_norm_ginibreL2Operator_le_frobenius _).trans ?_
  rw [← hSum]
  exact Finset.single_le_sum (fun _ _ => ginibreComplexFrobeniusSq_nonneg _) (Finset.mem_univ i)

set_option maxHeartbeats 4500000 in
theorem lintegral_crossoverPhysicalDefectStrictReserve_le (hL : 3 ≤ l+1)
    (x : X) {W θ T₀ D₀ A₀ : ℝ} (hW : 0 < W)
    (hθ : 0 ≤ θ) (hRatio : (l+1:ℝ)/W ≤ T₀) (hθT : θ*(2*(k+1:ℝ)*T₀) ≤ 1/8)
    (hD₀ : 0 ≤ D₀) (z : F → ℂ) (D : M) (a : J → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ A₀) (hD : ∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M)) ≤ D₀)
    (ε : ℝ) (hScale : W*(l+1:ℝ)*ε^2 = 1)
    (f : (P → ℂ) → ℝ≥0∞) (m : ℝ≥0∞) (hm : m ≠ ⊤) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let T (t : P → ℂ) := schurFlagUpperOfSpectral z t
    let B (t : P → ℂ) := (ε:ℂ)⁻¹ • T t
    let X₁ (t : P → ℂ) := W*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => T t-((ε:ℂ)*a i) • (1:M))
    let R (t : P → ℂ) := ginibreRingSpatialResidualBySite V (B t) D a ε
    (∀ t, f t ≤ ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (R t))))*m) →
    (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P *
      (∫⁻ t, ENNReal.ofReal (Real.exp (-X₁ t))*f t) ≤
      m * ENNReal.ofReal (‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2) *
        (2*((l+1:ℝ)*(k+1:ℝ)))^Fintype.card P) := by
  intro V T B X₁ R hF
  let b := Real.sqrt ((l+1:ℝ)*(k+1:ℝ))
  have hb : 0 < b := by unfold b; positivity
  have h := lintegral_crossoverSpatialDefectWeightedStrict_le hL x (b:=b) (τ:=0) (K:=0) (C:=0)
    hb (norm_ginibreFramePhysicalPrefix_le_normalized_mass x) hW hθ hRatio hθT hD₀
    z D a ha hD ε hScale f m hm
  have hDom (t : P → ℂ) : f t ≤ ENNReal.ofReal (crossoverSpatialDefectFrameFactor x (B t) D a ε 0 θ 0 0)*m := by
    simpa only [crossoverSpatialDefectFrameFactor,zero_mul,zero_add,add_zero] using hF t
  have h' := h hDom 0
  dsimp only at h'
  have hAll : {t : P → ℂ | 0 ≤ W*ginibreRingPhysicalSchurCost x (T t)} = Set.univ :=
    Set.eq_univ_of_forall fun t => mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg x (T t))
  rw [hAll,Measure.restrict_univ] at h'
  simpa only [b,Real.sq_sqrt (by positivity : 0 ≤ (l+1:ℝ)*(k+1:ℝ)),
    zero_mul,zero_add,zero_div,sub_zero] using h'

end NHBandPoisson
