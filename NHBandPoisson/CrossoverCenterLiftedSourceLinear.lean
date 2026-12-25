module

public import NHBandPoisson.CrossoverSpatialRegularResidual

/-! At the center the lifted residual is linear in the two microscopic
source matrices, with a mesh-uniform bound for its Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "T" => Matrix P P ℂ
local notation "Q" => Matrix (J×F) F ℂ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem crossoverPinnedSourceEntry_center_sub (G : J → M)
    (D₁ D₀ B₁ B₀ : M) (i j : J) :
    crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G (D₁-D₀) (B₁-B₀) 0 i j =
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D₁ B₁ 0 i j -
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D₀ B₀ 0 i j := by
  have h₁ (C A B : M) : C ⊗ₖ (A-B) = C ⊗ₖ A-C ⊗ₖ B := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  have h₂ (C A B : M) : (A-B) ⊗ₖ C = A ⊗ₖ C-B ⊗ₖ C := by
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  have hIf (p : Prop) [Decidable p] (A B : T) :
      (if p then A-B else 0) = (if p then A else 0)-(if p then B else 0) := by
    by_cases hp : p <;> simp [hp]
  simp only [crossoverPinnedSourceEntry, Pi.zero_apply, zero_smul, sub_zero,
    Matrix.sub_mul, h₁, h₂, hIf, smul_sub, Finset.sum_sub_distrib]
  abel

def crossoverCenterLiftedSourceResidual (Q₀ : Q) (D B : M) (ε : ℝ) : Matrix (J×P) (J×P) ℂ :=
  ginibreRingSpatialResidualBySite Q₀ B D 0 ε * ginibreRingCutAmplitudeTransfer Q₀

theorem crossoverCenterLiftedSourceResidual_sub (Q₀ : Q) (D₁ D₀ B₁ B₀ : M) (ε : ℝ) :
    crossoverCenterLiftedSourceResidual Q₀ (D₁-D₀) (B₁-B₀) ε =
      crossoverCenterLiftedSourceResidual Q₀ D₁ B₁ ε - crossoverCenterLiftedSourceResidual Q₀ D₀ B₀ ε := by
  simp only [crossoverCenterLiftedSourceResidual,
    ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  ext i j
  simp only [crossoverArcLiftedSourceResidual,Matrix.sub_apply,crossoverPinnedSourceEntry_center_sub,
    Matrix.sub_mul,mul_sub]

theorem crossoverCenterLiftedSourceResidual_smul (Q₀ : Q) (D B : M) (ε : ℝ) (c : ℂ) :
    crossoverCenterLiftedSourceResidual Q₀ (c • D) (c • B) ε =
      c • crossoverCenterLiftedSourceResidual Q₀ D B ε := by
  simp only [crossoverCenterLiftedSourceResidual,
    ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  ext i j
  have h := crossoverPinnedSourceEntry_smul ginibreRingOrdinaryWeight
    (fun a ↦ (ginibreRingBlockRows Q₀ a)ᴴ * ginibreRingBlockRows Q₀ a) D B 0 c i.1 j.1
  simp only [Pi.zero_apply,mul_zero] at h
  change crossoverPinnedSourceEntry ginibreRingOrdinaryWeight _ (c • D) (c • B) 0 i.1 j.1 = _ at h
  simp only [crossoverArcLiftedSourceResidual,Matrix.smul_apply,smul_eq_mul,h,Matrix.mul_smul,
    Matrix.smul_mul]
  ring

set_option maxHeartbeats 3400000 in
theorem ginibreComplexFrobeniusSq_crossoverCenterLiftedSourceResidual_le_source_norm
    (x : X) (D B : M) {W U : ℝ} (hW : 0 < W) (hU : 1 ≤ U) :
    let Q₀ := ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Q' := ginibreRingFrameNormalScale l • Q₀
    let F₀ (i : J) := (ginibreRingBlockRows Q₀ i)ᴴ * ginibreRingBlockRows Q₀ i
    let L (i : J) := ginibreRingBlockRows Q₀ i ⊗ₖ (1 : M)
    (∀ i, ‖F₀ i‖ ≤ U) →
    (∀ i, IsUnit (∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M).det) →
    (∀ i, ‖(∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖ ≤ U) →
    (∀ i, ‖L i‖ ≤ U) → (∀ i, ‖(L i)⁻¹‖ ≤ U) →
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    ginibreComplexFrobeniusSq (crossoverCenterLiftedSourceResidual Q' D B ε) ≤
      (l+1:ℝ)/W * ((k+1:ℝ)^6 * U^2 * (U+U^3))^2 * (max ‖D‖ ‖B‖)^2 := by
  intro Q₀ Q' F₀ L hF hS hSi hL hLi ε
  let r := max ‖D‖ ‖B‖
  let K := (l+1:ℝ)/W * ((k+1:ℝ)^6 * U^2 * (U+U^3))^2
  change ginibreComplexFrobeniusSq (crossoverCenterLiftedSourceResidual Q' D B ε) ≤ K * r^2
  have hr₀ : 0 ≤ r := (norm_nonneg D).trans (le_max_left _ _)
  by_cases hr : r = 0
  · have hD : D = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans_eq hr)
    have hB : B = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans_eq hr)
    rw [hD,hB,hr,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    have hZero := crossoverCenterLiftedSourceResidual_smul Q' (0:M) (0:M) ε 0
    simp only [zero_smul] at hZero
    rw [hZero]
    simp [ginibreComplexFrobeniusSq]
  · have hr' : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hr)
    let D' := (r:ℂ)⁻¹ • D
    let B' := (r:ℂ)⁻¹ • B
    have hScaled (M₀ : M) (hM : ‖M₀‖ ≤ r) : ‖(r:ℂ)⁻¹ • M₀‖ ≤ U := by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr₀]
      exact ((mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hr₀)).trans_eq
        (inv_mul_cancel₀ hr)).trans hU
    have hD' := hScaled D (le_max_left _ _)
    have hB' := hScaled B (le_max_right _ _)
    have h := ginibreComplexFrobeniusSq_ginibreRingSpatialLiftedResidual_le_of_heightFrame
      x B' D' 0 hW (zero_le_one.trans hU) (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD')
      (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hB') hF hS hSi hL hLi
    change ginibreComplexFrobeniusSq (crossoverCenterLiftedSourceResidual Q' D' B' ε) ≤ K at h
    have hD : D = (r:ℂ) • D' := by simp [D',smul_smul,hr]
    have hB : B = (r:ℂ) • B' := by simp [B',smul_smul,hr]
    conv_lhs => rw [hD,hB,crossoverCenterLiftedSourceResidual_smul]
    simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_of_nonneg hr₀]
    simp_rw [← Finset.mul_sum]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end NHBandPoisson
