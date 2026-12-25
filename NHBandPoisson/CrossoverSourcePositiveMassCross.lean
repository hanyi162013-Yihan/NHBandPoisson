module

public import NHBandPoisson.CrossoverSourcePositiveAnchoredCross
public import NHBandPoisson.GinibrePhysicalFrameHeight
public import NHBandPoisson.GinibrePhysicalFrameVolterra
public import NHBandPoisson.GinibreFrameMassNormalizationBounds

/-! Mean-mass normalization conjugates the cross quadratic by a
single, quantitatively controlled matrix on each anchored prefix tube. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "I" => Fin (l+1)
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 4900000 in
theorem norm_ginibreSourcePositive_massRoot_inv_le (u : U) {B : ℝ}
    (hBi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B) :
    ‖(ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix u))⁻¹‖ ≤ Real.sqrt (k+1:ℝ)*B := by
  let G := ginibreFrameAnchoredPrefix u
  let H := ginibreFramePhysicalPrefix u
  let R := ginibreFrameMassRoot l G
  have hSum : ∑ i, ginibreComplexFrobeniusSq (H i) = (l+1:ℝ)*(k+1:ℝ) := by
    have h := congrArg (fun A : M ↦ A.trace.re) (sum_ginibreFramePhysicalSiteMass u)
    change (∑ i, H i*(H i)ᴴ).trace.re = (((l+1:ℝ):ℂ) • (1:M)).trace.re at h
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
      smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re] at h
    simpa only [← ginibreComplexFrobeniusSq_adj (H _),ginibreComplexFrobeniusSq_eq_trace_re,
      Matrix.conjTranspose_conjTranspose] using h
  have hSite : ∃ i, ginibreComplexFrobeniusSq (H i) ≤ (k+1:ℝ) := by
    by_contra! h
    have hs := Finset.sum_lt_sum_of_nonempty (ι := I) Finset.univ_nonempty (fun i _ ↦ h i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_add,Nat.cast_one,hSum] at hs
    exact (lt_irrefl _) hs
  obtain ⟨i,hi⟩ := hSite
  have hH : ‖H i‖ ≤ Real.sqrt (k+1:ℝ) := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    ((sq_norm_ginibreL2Operator_le_frobenius _).trans hi)
  have hEq : R⁻¹ = H i * (G i)⁻¹ := by
    change R⁻¹ = (R⁻¹*G i)*(G i)⁻¹
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _,Matrix.mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (ginibreFrameActualTangentPrefix u i).isUnit
  rw [hEq]
  exact (norm_mul_le _ _).trans (mul_le_mul hH (hBi i) (norm_nonneg _) (Real.sqrt_nonneg _))

set_option maxHeartbeats 6200000 in
theorem crossoverSourcePositive_physicalCross_eq_conjugated (u : U) :
    let e := finRotate (l+1)
    let R := ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix u)
    let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
    let F₀ := ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u)
    crossoverRingFrameCrossQuadratic e F = R⁻¹ * crossoverRingFrameCrossQuadratic e F₀ * R := by
  intro e R F F₀
  let J (i : I) := ginibreFrameActualTangentPrefix u i
  let H (i : I) : Mˣ := ((Matrix.isUnit_iff_isUnit_det _).mpr (ginibreFramePhysicalPrefix_isUnit_det u i)).unit
  have hH (i : I) : (H i : M) = ginibreFramePhysicalPrefix u i := IsUnit.unit_spec _
  have hF : F = frameMassGram ∘ H := by funext i; simp only [F,ginibreFrameSiteMass,Function.comp_apply,frameMassGram,hH]
  have hF₀ : F₀ = frameMassGram ∘ J := rfl
  have hInc (i : I) : frameMassIncrement e H i = frameMassIncrement e J i := by
    apply Units.ext
    simp only [frameMassIncrement,Units.val_mul,Matrix.coe_units_inv,hH]
    exact ginibreFramePhysicalPrefix_relative u i (e i)
  have hu (i : I) : IsUnit (ginibreFrameAnchoredPrefix u i) := (J i).isUnit
  rw [hF,hF₀,crossoverRingFrameCrossQuadratic_eq_localGramProduct,crossoverRingFrameCrossQuadratic_eq_localGramProduct]
  simp only [hInc,hH,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hNorm : ginibreFramePhysicalPrefix u i = R⁻¹*(J i : M) := rfl
  have hInv : (ginibreFramePhysicalPrefix u i)⁻¹ = (J i : M)⁻¹*R :=
    ginibreMassNormalizedFrame_inv l _ hu i
  rw [hInv,hNorm]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 3700000 in
theorem norm_crossoverSourcePositive_physicalCross_sub_le (u : U) (c : ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hH : ∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B)
    (hHi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B) :
    let e := finRotate (l+1)
    let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
    let F₀ := ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u)
    ‖crossoverRingFrameCrossQuadratic e F - c • (1:M)‖ ≤
      (Real.sqrt (k+1:ℝ)*B^2) * ‖crossoverRingFrameCrossQuadratic e F₀ - c • (1:M)‖ := by
  intro e F F₀
  let R := ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix u)
  have hU (i : I) : IsUnit (ginibreFrameAnchoredPrefix u i) := (ginibreFrameActualTangentPrefix u i).isUnit
  have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp (ginibreFrameMassRoot_posDef l _ hU).isUnit
  have hRb : ‖R‖ ≤ B := norm_ginibreFrameMassRoot_le l _ hU hB hH
  have hRib : ‖R⁻¹‖ ≤ Real.sqrt (k+1:ℝ)*B := norm_ginibreSourcePositive_massRoot_inv_le u hHi
  have hs : R⁻¹*(c • (1:M))*R = c • (1:M) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.nonsing_inv_mul _ hR]
  have hEq : crossoverRingFrameCrossQuadratic e F - c • (1:M) =
      R⁻¹*(crossoverRingFrameCrossQuadratic e F₀ - c • (1:M))*R := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hs,crossoverSourcePositive_physicalCross_eq_conjugated]
  rw [hEq]
  let d := ‖crossoverRingFrameCrossQuadratic e F₀ - c • (1:M)‖
  calc
    _ ≤ (‖R⁻¹‖*d)*‖R‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.sqrt (k+1:ℝ)*B*d)*B :=
      mul_le_mul (mul_le_mul_of_nonneg_right hRib (norm_nonneg _)) hRb (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NHBandPoisson
