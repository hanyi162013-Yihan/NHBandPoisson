module

public import NHBandPoisson.CrossoverDefectDeterminant
public import NHBandPoisson.CrossoverMatrixInverseSums
public import NHBandPoisson.GinibreSchurNormTest

/-! Independent radius choices keep the perturbed base invertible
and bound its determinant by a factor for each damaged row. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverDefectRowRadius (C : ℝ) (S : Finset I) (E : M) (i : I) : ℝ :=
  ((2*C)*max (S.card:ℝ) 1)⁻¹/(1+(∑ j,‖E i j‖))

theorem crossoverDefectRowRadius_pos {C : ℝ} (hC : 0<C)
    (S : Finset I) (E : M) (i : I) : 0<crossoverDefectRowRadius C S E i := by
  unfold crossoverDefectRowRadius
  have hN : 0<max (S.card:ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
  positivity

set_option maxHeartbeats 2000000 in
theorem crossoverDefectRowPerturbation_sums_le [Nonempty I]
    (A E : M) (S : Finset I) (hA : IsUnit A.det) {C : ℝ} (hC : 0<C)
    (hRow : ∀ i, (∑ j,‖A⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖A⁻¹ i j‖)≤C)
    (hE : ∀ i∉S,∀ j,E i j=0) (w : I→ℂ)
    (hw : ∀ i∈S, ‖w i‖=crossoverDefectRowRadius C S E i) :
    let B := A+Matrix.diagonal w*E
    IsUnit B.det ∧ ‖B⁻¹‖≤2*C ∧
      (∀ i, (∑ j,‖B⁻¹ i j‖)≤2*C) ∧ (∀ j, (∑ i,‖B⁻¹ i j‖)≤2*C) ∧
      ‖B.det‖≤2^S.card*‖A.det‖ := by
  intro B
  let N := max (S.card:ℝ) 1
  let ε := (2*C)⁻¹
  let δ := ((2*C)*N)⁻¹
  let E₀ := Matrix.diagonal w*E
  have hN : 1≤N := le_max_right _ _
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hε : 0<ε := inv_pos.mpr (mul_pos two_pos hC)
  have hδ : 0<δ := inv_pos.mpr (mul_pos (mul_pos two_pos hC) hN₀)
  have hδ' : δ=ε/N := by unfold δ ε; rw [_root_.mul_inv_rev,div_eq_mul_inv,mul_comm]
  have hδε : δ≤ε := by rw [hδ']; exact div_le_self hε.le hN
  have hE₀ (i : I) (hi : i∉S) (j : I) : E₀ i j=0 := by
    simp [E₀,Matrix.diagonal_mul,hE i hi j]
  have hRowE (i : I) : (∑ j,‖E₀ i j‖)≤δ := by
    by_cases hi : i∈S
    · let X := ∑ j,‖E i j‖
      have hX : 0≤X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      simp only [E₀,Matrix.diagonal_mul,norm_mul,← Finset.mul_sum,hw i hi]
      change (δ/(1+X))*X≤δ
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<1+X)]
      nlinarith only [hδ]
    · simp only [hE₀ i hi,norm_zero,Finset.sum_const_zero]
      exact hδ.le
  have hColE (j : I) : (∑ i,‖E₀ i j‖)≤ε := by
    have hRest : (∑ i∈S,‖E₀ i j‖)=∑ i,‖E₀ i j‖ :=
      Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by rw [hE₀ i hi,norm_zero])
    rw [← hRest]
    calc
      _ ≤ ∑ _ ∈ S,δ := Finset.sum_le_sum (fun i _ ↦
        (Finset.single_le_sum (fun k _ ↦ norm_nonneg (E₀ i k)) (Finset.mem_univ j)).trans (hRowE i))
      _ = δ*S.card := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ε := by
        rw [hδ',div_mul_eq_mul_div,div_le_iff₀ hN₀]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have hDiff : B-A=E₀ := add_sub_cancel_left _ _
  have hScale : C*ε=1/2 := by unfold ε; field_simp [hC.ne']
  have hSmall : C*ε≤1/2 := hScale.le
  obtain ⟨hB,hRB,hCB⟩ := isUnit_det_matrixPerturbed_and_inverse_sums_le A B hA hC.le hε.le
    hSmall hRow hCol (fun i ↦ by rw [hDiff]; exact (hRowE i).trans hδε)
      (fun j ↦ by rw [hDiff]; exact hColE j)
  have hAInv : ‖A⁻¹‖≤C :=
    (l2_norm_le_ginibreComplexSchurTest _ hC.le hC.le hRow hCol).trans_eq
      (by rw [← sq,Real.sqrt_sq hC.le])
  have hC₀ : 0≤2*C := by positivity
  have hBInv : ‖B⁻¹‖≤2*C :=
    (l2_norm_le_ginibreComplexSchurTest _ hC₀ hC₀ hRB hCB).trans_eq
      (by rw [← sq,Real.sqrt_sq hC₀])
  refine ⟨hB,hBInv,hRB,hCB,?_⟩
  have hRatio := norm_det_crossoverDefect_ratio_le_indexed A hA (1:M) E₀
  rw [norm_one,mul_one,Matrix.one_mul,norm_div] at hRatio
  let f (i : I) := 1+‖crossoverMatrixRow E₀ i‖*‖A⁻¹‖
  have hRatio' : ‖B.det‖/‖A.det‖≤∏ i,f i := hRatio
  have hOut (i : I) (hi : i∉S) : f i=1 := by
    have hZero : crossoverMatrixRow E₀ i=0 := by ext u j; exact hE₀ i hi j
    simp [f,hZero]
  have hProd : (∏ i∈S,f i)=∏ i,f i :=
    Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ hOut i hi)
  rw [← hProd] at hRatio'
  have hPoint (i : I) : f i≤2 := by
    have hr := (norm_crossoverMatrixRow_le_sum_norm E₀ i).trans ((hRowE i).trans hδε)
    have h := mul_le_mul hr hAInv (norm_nonneg _) hε.le
    unfold f
    nlinarith only [h,hSmall]
  have hS : (∏ i∈S,f i)≤2^S.card := by
    calc
      _ ≤ ∏ _ ∈ S,(2:ℝ) := Finset.prod_le_prod₀ (fun i _ ↦ by unfold f; positivity)
        (fun i _ ↦ hPoint i)
      _ = _ := Finset.prod_const 2
  exact (div_le_iff₀ (norm_pos_iff.mpr hA.ne_zero)).mp (hRatio'.trans hS)

end NHBandPoisson
