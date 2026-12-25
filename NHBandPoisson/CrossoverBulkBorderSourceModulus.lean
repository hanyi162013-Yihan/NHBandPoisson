module

public import NHBandPoisson.CrossoverPhysicalCenterBorderComparison
public import NHBandPoisson.CrossoverCenterLiftedSourceLinear

/-! A change of the two finite sources has a dimension-independent
effect on the normalized border. The Hilbert–Schmidt perturbation
and the ordinary trace both enter this estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "I" => J×(F×F)
local notation "D" => Matrix I I ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "U" => ComplexUnitary F

theorem crossoverPhysicalGaugedResidual_sub (u : J→U) (Z₁ Z₀ : D) :
    crossoverPhysicalGaugedResidual u Z₁ - crossoverPhysicalGaugedResidual u Z₀ =
      crossoverPhysicalGaugedResidual u (Z₁-Z₀) := by
  unfold crossoverPhysicalGaugedResidual
  ext (i|i) (j|j) <;>
    simp only [Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,sub_self,
      Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.neg_apply,Matrix.zero_apply]
  abel

theorem crossoverPhysicalGaugedResidual_real_smul (u : J→U) (c : ℝ) (Z : D) :
    crossoverPhysicalGaugedResidual u ((c:ℂ) • Z) =
      (c:ℂ) • crossoverPhysicalGaugedResidual u Z := by
  unfold crossoverPhysicalGaugedResidual
  ext (i|i) (j|j) <;>
    simp [Matrix.conjTranspose_smul,Matrix.smul_apply,smul_eq_mul,
      mul_neg]

theorem norm_crossoverBulkGaugedSourceTrace_le
    (u : J→U) (G : A) (Q : Matrix (J×F) F ℂ) (σ : ℝ) {C : ℝ}
    (h : ∀ D₀ B₀ : M,‖D₀‖≤1 → ‖B₀‖≤1 →
      ‖(G⁻¹*crossoverPhysicalGaugedResidual u (crossoverCenterLiftedSourceResidual Q D₀ B₀ σ)).trace‖≤C)
    (D₀ B₀ : M) :
    ‖(G⁻¹*crossoverPhysicalGaugedResidual u (crossoverCenterLiftedSourceResidual Q D₀ B₀ σ)).trace‖≤
      C*max ‖D₀‖ ‖B₀‖ := by
  let t := max ‖D₀‖ ‖B₀‖
  have ht₀ : 0≤t := (norm_nonneg _).trans (le_max_left _ _)
  by_cases ht : t=0
  · have hD : D₀=0 := norm_le_zero_iff.mp ((le_max_left _ _).trans_eq ht)
    have hB : B₀=0 := norm_le_zero_iff.mp ((le_max_right _ _).trans_eq ht)
    rw [hD,hB]
    have hz : crossoverCenterLiftedSourceResidual Q (0:M) 0 σ=0 := by
      simpa only [zero_smul] using crossoverCenterLiftedSourceResidual_smul Q (0:M) 0 σ 0
    rw [hz]
    simp [crossoverPhysicalGaugedResidual]
  · let D' := ((t:ℂ)⁻¹) • D₀
    let B' := ((t:ℂ)⁻¹) • B₀
    have hT : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht
    have hNorm (P : M) (hP : ‖P‖≤t) : ‖((t:ℂ)⁻¹) • P‖≤1 := by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht₀]
      exact (mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr ht₀)).trans_eq (inv_mul_cancel₀ ht)
    have hD : (t:ℂ) • D'=D₀ := by simp [D',smul_smul,hT]
    have hB : (t:ℂ) • B'=B₀ := by simp [B',smul_smul,hT]
    conv_lhs => rw [← hD,← hB,crossoverCenterLiftedSourceResidual_smul,
      crossoverPhysicalGaugedResidual_real_smul,Matrix.mul_smul,Matrix.trace_smul,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg ht₀]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (h D' B' (hNorm D₀ (le_max_left _ _))
      (hNorm B₀ (le_max_right _ _))) ht₀

theorem norm_det_crossoverPhysicalGaugedBorderNormalized_sub_le (x : X) (u : J→U)
    (G : A) (Z₀ Z₁ : D) {H C T E : ℝ} :
    let A₀ := crossoverPhysicalGaugedBorderNormalized x u G Z₀
    let A₁ := crossoverPhysicalGaugedBorderNormalized x u G Z₁
    ginibreComplexFrobeniusSq A₀≤H → ginibreComplexFrobeniusSq A₁≤H →
    A₀.trace.re≤C → A₁.trace.re≤C → ‖A₁.trace-A₀.trace‖≤T → T≤1 →
    ‖G⁻¹‖^2*(2*ginibreComplexFrobeniusSq (Z₁-Z₀))≤E^2 → 0≤E →
    ‖(1+A₁).det-(1+A₀).det‖≤
      Real.exp C*(Real.exp (4*H+1)*E+2*Real.exp (H/2)*T) := by
  intro A₀ A₁ h₀ h₁ hC₀ hC₁ hT hT₁ hE hE₀
  have hDet (B : Matrix ((F×F⊕F×F)⊕(I⊕I)) ((F×F⊕F×F)⊕(I⊕I)) ℂ) :
      (1+B).det=Complex.exp B.trace*crossoverFiniteDet₂ B := by
    rw [crossoverFiniteDet₂,mul_left_comm,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  rw [hDet,hDet]
  apply norm_crossoverArcWeightedDet₂_sub_le A₀ A₁ _ _ h₀ hC₀ hC₁ hT₁ hT
  refine (norm_crossoverFiniteDet₂_sub_le A₀ A₁).trans ?_
  apply mul_le_mul
  · exact Real.exp_le_exp.mpr (by linarith only [h₀,h₁])
  · exact ((Real.sqrt_le_sqrt
      (ginibreComplexFrobeniusSq_crossoverPhysicalGaugedBorderNormalized_sub_le x u G Z₀ Z₁)).trans
        (Real.sqrt_le_sqrt hE)).trans_eq (Real.sqrt_sq hE₀)
  · exact Real.sqrt_nonneg _
  · exact Real.exp_nonneg _

end NHBandPoisson
