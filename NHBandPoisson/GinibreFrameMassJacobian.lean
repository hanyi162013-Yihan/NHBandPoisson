module

public import NHBandPoisson.GinibreFrameMassNormalizationBounds
public import NHBandPoisson.GinibreFramePrefixDeviation
public import NHBandPoisson.BoxResolventMoments
public import NHBandPoisson.GinibreBorderPerturbationNorms

/-! The inverse-mass Jacobian on the actual normalized prefix has a pointwise
bound by the measured prefix deviation times a fixed-degree polynomial. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

namespace NHBandPoisson

variable {k n : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => (GinibreHermitianComponent k → RingIncrements (n+1))
local notation "I" => Fin (n+1)

def ginibreFrameAnchoredPrefix (x : U) (i : I) : M :=
  (ginibreFrameActualTangentPrefix x i).val

def ginibreFramePhysicalPrefix (x : U) : I → M :=
  ginibreMassNormalizedFrame n (ginibreFrameAnchoredPrefix x)

def ginibreFramePhysicalJacobian (x : U) : ℂ :=
  (ginibreCycleInverseMassMean n (ginibreFramePhysicalPrefix x)).det

private theorem isUnit_ginibreFrameAnchoredPrefix (x : U) (i : I) :
    IsUnit (ginibreFrameAnchoredPrefix x i) := (ginibreFrameActualTangentPrefix x i).isUnit

theorem ginibreFramePhysicalPrefix_mean_mass (x : U) :
    ginibreFrameMeanMass n (ginibreFramePhysicalPrefix x)=1 :=
  ginibreFrameMeanMass_normalized n _ (isUnit_ginibreFrameAnchoredPrefix x)

theorem ginibreFramePhysicalPrefix_relative (x : U) (i j : I) :
    (ginibreFramePhysicalPrefix x i)⁻¹*ginibreFramePhysicalPrefix x j=
      (ginibreFrameAnchoredPrefix x i)⁻¹*ginibreFrameAnchoredPrefix x j :=
  ginibreMassNormalizedFrame_relative n _ (isUnit_ginibreFrameAnchoredPrefix x) i j

theorem measurable_ginibreFramePhysicalPrefix (i : I) :
    Measurable (fun x : U ↦ ginibreFramePhysicalPrefix x i) := by
  have hH (j : I) : Measurable (fun x : U ↦ ginibreFrameAnchoredPrefix x j) :=
    measurable_ginibreFrameActualTangentPrefix_val j
  have hA : Measurable (fun x : U ↦ ginibreFrameMeanMass n (ginibreFrameAnchoredPrefix x)) := by
    unfold ginibreFrameMeanMass ginibreCycleMean
    exact (Finset.measurable_sum _ fun j _ ↦ (hH j).mul
      (continuous_id.matrix_conjTranspose.measurable.comp (hH j))).const_smul ((((n+1:ℕ):ℝ)⁻¹):ℝ)
  have hS := CFC.measurable_sqrt.comp hA
  exact (measurable_complexMatrixInverse.comp hS).mul (hH i)

theorem measurable_ginibreFramePhysicalJacobian :
    Measurable (ginibreFramePhysicalJacobian (k:=k) (n:=n)) := by
  apply continuous_id.matrix_det.measurable.comp
  have hG (j : I) : Measurable (fun x : U ↦ ginibreFramePhysicalPrefix x j) :=
    measurable_ginibreFramePhysicalPrefix j
  exact (Finset.measurable_sum _ fun j _ ↦ measurable_complexMatrixInverse.comp
    ((hG j).mul (continuous_id.matrix_conjTranspose.measurable.comp (hG j)))).const_smul ((((n+1:ℕ):ℝ)⁻¹):ℝ)

theorem norm_ginibreL2Operator_le_card_mul_entry (A : M) {t : ℝ} (ht : 0≤t)
    (h : ∀ i j, ‖A i j‖≤t) : ‖A‖≤(k:ℝ)*t := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius A).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, t^2 := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h j i) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem norm_ginibreFramePhysicalPrefix_sub_one_le (hk : 0<k) (x : U)
    (hTube : (k:ℝ)*ginibreFrameActualPrefixDeviation x≤1/6) (i : I) :
    ‖ginibreFramePhysicalPrefix x i-1‖≤8*(k*ginibreFrameActualPrefixDeviation x) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hD := ginibreFrameActualPrefixDeviation_nonneg x
  exact norm_ginibreMassNormalizedFrame_sub_one_le n _ (isUnit_ginibreFrameAnchoredPrefix x)
    (by positivity) hTube (fun j ↦ norm_ginibreL2Operator_le_card_mul_entry _ hD
      (norm_ginibreFrameActualPrefix_sub_one_le x j)) i

theorem exists_norm_ginibreFramePhysicalJacobian_sub_one_le (k : ℕ) (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (x : GinibreHermitianComponent k → RingIncrements (n+1)),
      let t := (k:ℝ)*ginibreFrameActualPrefixDeviation x
      ‖ginibreFramePhysicalJacobian x-1‖≤C*t*(1+t)^(4*k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let C₁ := (k.factorial:ℝ)*k*96*(2:ℝ)^k
  let C₂ := 96*((k.factorial:ℝ)+1)
  have h₁ : 0≤C₁ := by unfold C₁; positivity
  have h₂ : 0<C₂ := by unfold C₂; positivity
  refine ⟨C₁+C₂,add_pos_of_nonneg_of_pos h₁ h₂,?_⟩
  intro n x t
  let H := ginibreFrameAnchoredPrefix x
  have hD := ginibreFrameActualPrefixDeviation_nonneg x
  have ht : 0≤t := by unfold t; positivity
  have hP : 1≤(1+t)^(4*k) := one_le_pow₀ (by linarith only [ht])
  by_cases hSmall : t≤1/96
  · have h := norm_det_ginibreCycleInverseMassMean_sub_one_le n (ginibreFramePhysicalPrefix x)
      (t:=8*t) (by positivity) (by linarith only [hSmall])
      (norm_ginibreFramePhysicalPrefix_sub_one_le hk x (hSmall.trans (by norm_num)))
    change ‖(ginibreCycleInverseMassMean n (ginibreFramePhysicalPrefix x)).det-1‖≤_
    simp only [Fintype.card_fin] at h
    calc
      _ ≤ C₁*t := h.trans_eq (by unfold C₁; ring)
      _ ≤ (C₁+C₂)*t*1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith only [h₂]) ht
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  · have hNorm (A : Matrix (Fin k) (Fin k) ℂ) (hA : ∀ i j, ‖(A-1) i j‖≤ginibreFrameActualPrefixDeviation x) :
        ‖A‖≤1+t := by
      rw [show A=(1:Matrix (Fin k) (Fin k) ℂ)+(A-1) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      exact add_le_add le_rfl (norm_ginibreL2Operator_le_card_mul_entry _ hD hA)
    have hInv (i : Fin (n+1)) : (H i)⁻¹=((ginibreFrameActualTangentPrefix x i)⁻¹ : (Matrix (Fin k) (Fin k) ℂ)ˣ).val := by
      apply Matrix.inv_eq_right_inv
      exact Units.mul_inv _
    have h := norm_det_ginibreMassNormalizedFrame_inverseMean_le n H (isUnit_ginibreFrameAnchoredPrefix x)
      (b:=1+t) (by positivity) (fun i ↦ hNorm (H i) (norm_ginibreFrameActualPrefix_sub_one_le x i))
      (fun i ↦ by rw [hInv i]; exact hNorm _ (norm_ginibreFrameActualPrefix_inv_sub_one_le x i))
    simp only [Fintype.card_fin, ← pow_mul] at h
    have hN : ‖ginibreFramePhysicalJacobian x‖≤(k.factorial:ℝ)*(1+t)^(4*k) := h
    have hC : (k.factorial:ℝ)+1≤(C₁+C₂)*t := by
      have ht' : 1/96≤t := le_of_lt (not_le.mp hSmall)
      calc
        _ = C₂*(1/96) := by unfold C₂; ring
        _ ≤ C₂*t := mul_le_mul_of_nonneg_left ht' h₂.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h₁]) ht
    calc
      _ ≤ ‖ginibreFramePhysicalJacobian x‖+1 := (norm_sub_le _ _).trans_eq (by rw [norm_one])
      _ ≤ ((k.factorial:ℝ)+1)*(1+t)^(4*k) := by rw [add_mul,one_mul]; exact add_le_add hN hP
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end NHBandPoisson
