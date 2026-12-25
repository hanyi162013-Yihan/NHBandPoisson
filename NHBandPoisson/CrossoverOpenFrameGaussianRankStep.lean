module

public import NHBandPoisson.CrossoverOpenFrameTransfer
public import NHBandPoisson.GinibreDisjointIntervalExponential
public import NHBandPoisson.GinibreFrameHierarchicalTransferMGF

/-! The open rank recursion bounds the conditional exponential transfer
moment using only covariance bounds for the diagonal and shear. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

local notation "J[" L "]" => Fin L
local notation "F[" k "]" => Fin k
local notation "A[" L "]" => EuclideanSpace ℝ (J[L] × Fin 1)
local notation "Z[" L "," k "]" => EuclideanSpace ℝ (J[L] × (F[k] × Fin 2))

def crossoverOpenFrameGaussianDiagonal {L : ℕ} (a : A[L]) (i : J[L]) : ℝ :=
  2*a (i,0)

def crossoverOpenFrameGaussianShear {L k : ℕ} (z : Z[L,k]) (i : J[L]) (j : F[k]) : ℂ :=
  ⟨z (i,j,0),z (i,j,1)⟩

theorem ginibreLineIntervalScalarCoordinates_openGaussianDiagonal {L : ℕ} (a : A[L]) :
    ginibreLineIntervalScalarCoordinates (fun i => crossoverOpenFrameGaussianDiagonal a i/2) = a := by
  ext ⟨i,j⟩
  have h : j=0 := Subsingleton.elim _ _
  subst j
  change 2*a (i,0)/2=a (i,0)
  ring

theorem ginibreSiteComplexRealification_openGaussianShear {L k : ℕ} (z : Z[L,k]) :
    ginibreSiteComplexRealification (crossoverOpenFrameGaussianShear z) = z := by
  ext ⟨i,j,p⟩
  change (if p=0 then z (i,j,0) else z (i,j,1))=z (i,j,p)
  fin_cases p <;> simp

theorem crossoverOpenFrameDisjointTransferLog_nonneg {L k : ℕ} (j : ℕ)
    (x : J[L] → HermitianMatrixCoordinates k) :
    0 ≤ crossoverOpenFrameDisjointTransferLog j x := by
  simpa only [crossoverOpenFrameDisjointTransferLog,Finset.sum_empty] using
    sum_le_ginibreDisjointIntervalSumMaximum (crossoverOpenFrameIntervalTransferLog x) ∅ (j:=j)
      (mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp,by simp⟩)

private theorem lintegral_exp_le_of_integral_exp_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {r : ℝ} (hI : Integrable (fun x ↦ Real.exp (f x)) μ)
    (h : (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp r) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.ofReal (Real.exp r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

set_option maxHeartbeats 5500000 in
theorem exists_lintegral_exp_crossoverOpenFrameGaussian_rank_step_le (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {L : ℕ}, 0 < L → ∀ {v : ℝ≥0}, 0 < v →
      ∀ {S : Matrix (J[L] × Fin 1) (J[L] × Fin 1) ℝ}
        {T : Matrix (J[L] × (F[k] × Fin 2)) (J[L] × (F[k] × Fin 2)) ℝ},
      S.PosSemidef → ((v:ℝ) • 1-S).PosSemidef →
      T.PosSemidef → ((v:ℝ) • 1-T).PosSemidef →
      ∀ (x : J[L] → HermitianMatrixCoordinates k) (j : ℕ) {t : ℝ}, 0 ≤ t →
      let μ := multivariateGaussian (0:A[L]) S
      let ν := multivariateGaussian (0:Z[L,k]) T
      (∫⁻ a : A[L], ∫⁻ z : Z[L,k], ENNReal.ofReal (Real.exp
        (t*crossoverOpenFrameDisjointTransferLog j
          (ginibreFrameRankAssemble x (crossoverOpenFrameGaussianDiagonal a)
            (crossoverOpenFrameGaussianShear z)))) ∂ν ∂μ) ≤
        ENNReal.ofReal (Real.exp ((2*t)*crossoverOpenFrameDisjointTransferLog j x+
          C*t*j*Real.sqrt (L*(v:ℝ))+D*t^2*(L*(v:ℝ)))) := by
  obtain ⟨C₁,hC₁,H₁⟩ := exists_integral_exp_ginibreDisjointCutIntervalSupport_le
    (U:=Fin 1) (V:=EuclideanSpace ℝ (Fin 1))
  obtain ⟨C₂,hC₂,H₂⟩ := exists_integral_exp_ginibreDisjointCutIntervalSupport_le
    (U:=F[k] × Fin 2) (V:=EuclideanSpace ℝ (F[k] × Fin 2))
  let γ := (k+1:ℝ)*Real.sqrt (k:ℝ)
  let C := 2*C₁+γ*C₂
  let D := (Real.pi^2/8)*(4+γ^2)
  have hγ : 0 ≤ γ := by unfold γ; positivity
  refine ⟨C,D,?_,?_,?_⟩
  · unfold C
    positivity
  · unfold D
    positivity [Real.pi_pos]
  intro L hL v hv S T hS hSV hT hTV x j t ht μ ν
  let w := (L:ℝ)*(v:ℝ)
  let B₁ (_ : Fin L) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let Φ := ginibreLinearSupport (ginibreDisjointIntervalVectors B₁ (ginibreCutIntervals L) j)
  let f (a : A[L]) := ENNReal.ofReal (Real.exp ((2*t)*Φ a))
  let c := ENNReal.ofReal (Real.exp ((2*t)*crossoverOpenFrameDisjointTransferLog j x))
  let D₁ := ENNReal.ofReal (Real.exp (C₁*(2*t)*j*Real.sqrt w+(Real.pi^2/8)*(2*t)^2*w))
  let D₂ := ENNReal.ofReal (Real.exp (C₂*(t*γ)*j*Real.sqrt w+(Real.pi^2/8)*(t*γ)^2*w))
  have hF := (H₁ hL hv hS hSV B₁ j).2 (show 0 ≤ 2*t by positivity)
  have hFD : (∫⁻ a, f a ∂μ) ≤ D₁ := lintegral_exp_le_of_integral_exp_le hF.1 hF.2
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD₂ : D₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hStep (a : A[L]) :
      (∫⁻ z : Z[L,k], ENNReal.ofReal (Real.exp
        (t*crossoverOpenFrameDisjointTransferLog j
          (ginibreFrameRankAssemble x (crossoverOpenFrameGaussianDiagonal a)
            (crossoverOpenFrameGaussianShear z)))) ∂ν) ≤ c*(f a*D₂) := by
    let B (i : Fin L) := ginibreFrameTriangularUnit (x i)
    let d (i : Fin L) := crossoverOpenFrameGaussianDiagonal a i/2
    let B₂ := ginibreComplexIntervalWeights (ginibreFrameRowPrefixWeight B d)
    let Ψ := ginibreLinearSupport (ginibreDisjointIntervalVectors B₂ (ginibreCutIntervals L) j)
    let g (z : Z[L,k]) := ENNReal.ofReal (Real.exp ((t*γ)*Ψ z))
    have hG := (H₂ hL hv hT hTV B₂ j).2 (mul_nonneg ht hγ)
    have hGD : (∫⁻ z, g z ∂ν) ≤ D₂ := lintegral_exp_le_of_integral_exp_le hG.1 hG.2
    have hPoint (z : Z[L,k]) : crossoverOpenFrameDisjointTransferLog j
        (ginibreFrameRankAssemble x (crossoverOpenFrameGaussianDiagonal a)
          (crossoverOpenFrameGaussianShear z)) ≤
        2*crossoverOpenFrameDisjointTransferLog j x+2*Φ a+γ*Ψ z := by
      by_cases hk : 0<k
      · have h := crossoverOpenFrameDisjointTransferLog_assemble_le hk x
          (crossoverOpenFrameGaussianDiagonal a) (crossoverOpenFrameGaussianShear z) j
        dsimp only at h
        rw [ginibreLineIntervalScalarCoordinates_openGaussianDiagonal,
          ginibreSiteComplexRealification_openGaussianShear] at h
        exact h
      · obtain rfl : k=0 := Nat.eq_zero_of_not_pos hk
        have h := crossoverOpenFrameDisjointTransferLog_rank_one_le x
          (crossoverOpenFrameGaussianDiagonal a) (crossoverOpenFrameGaussianShear z) j
        dsimp only at h
        rw [ginibreLineIntervalScalarCoordinates_openGaussianDiagonal] at h
        have hΦ : 0 ≤ Φ a := by
          simpa only [Φ,Finset.sum_empty] using sum_abs_ginibreScalarCutIntervalSum_le_support
            a ∅ j (by simp) (by simp) (by simp)
        have hX := crossoverOpenFrameDisjointTransferLog_nonneg j x
        have hγ₀ : γ=0 := by unfold γ; simp
        rw [hγ₀,zero_mul,add_zero]
        exact h.trans (by linarith only [hΦ,hX])
    refine (lintegral_mono (g := fun z => (c*f a)*g z) (fun z => ?_)).trans ?_
    · change _ ≤ (c*f a)*g z
      unfold c f g
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity),
        ← Real.exp_add,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (hPoint z) ht]
    · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top),mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hGD)
  refine (lintegral_mono hStep).trans ?_
  rw [lintegral_const_mul' _ _ hc,lintegral_mul_const' _ _ hD₂]
  refine (mul_le_mul' le_rfl (mul_le_mul' hFD le_rfl)).trans_eq ?_
  unfold c D₁ D₂
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add,← Real.exp_add]
  congr 2
  unfold C D w
  ring

end NHBandPoisson
