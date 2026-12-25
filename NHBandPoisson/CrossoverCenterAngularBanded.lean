module

public import NHBandPoisson.CrossoverCenterAngularEdge
public import NHBandPoisson.CrossoverBlockPeriodicQuadraticDeterminant

/-! In block order the center angular perturbation has two offsets
and a rowwise envelope from the norm of the corresponding increment. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "I" => J × (Bool × (F × F))
local notation "P" => Matrix I I ℂ

def crossoverCenterAngularBlockEquiv (k l : ℕ) :
    (Fin (l+1) × (Bool × (Fin k × Fin k))) ≃ ((Fin (l+1) ⊕ Fin (l+1)) × (Fin k × Fin k)) where
  toFun i := (ginibreSiteEdgeLabel i.2.1 i.1,i.2.2)
  invFun i := (i.1.elim (fun j ↦ (j,true,i.2)) (fun j ↦ (j,false,i.2)))
  left_inv := by rintro ⟨i,s,p⟩; cases s <;> rfl
  right_inv := by rintro ⟨i,p⟩; cases i <;> rfl

def crossoverCenterAngularBandedPerturbation (Z : J → M) : P :=
  (crossoverCenterAngularEdgePerturbation Z).submatrix (crossoverCenterAngularBlockEquiv k l)
    (crossoverCenterAngularBlockEquiv k l)

theorem crossoverCenterAngularBandedPerturbation_apply (Z : J → M) (i j : I) :
    crossoverCenterAngularBandedPerturbation Z i j =
      (if i.2.1=false ∧ j.2.1=false ∧ j.1=i.1 then
        (2/9:ℂ)*(1:M) i.2.2.1 j.2.2.1*Z i.1 i.2.2.2 j.2.2.2 else 0) +
      (if i.2.1=false ∧ j.2.1=false ∧ j.1=i.1+1 then
        (1/9:ℂ)*(1:M) i.2.2.1 j.2.2.1*Z i.1 i.2.2.2 j.2.2.2 else 0) := by
  unfold crossoverCenterAngularBandedPerturbation crossoverCenterAngularEdgePerturbation
  simp only [Matrix.submatrix_apply, crossoverCenterAngularBlockEquiv, Equiv.coe_fn_mk,
    Matrix.add_apply, ginibreShiftedBlockPerturbation_apply_labels, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, add_zero, mul_assoc]

theorem crossoverCenterAngularBandedPerturbation_add (Z T : J → M) :
    crossoverCenterAngularBandedPerturbation (Z+T) =
      crossoverCenterAngularBandedPerturbation Z+crossoverCenterAngularBandedPerturbation T := by
  ext i j
  simp only [crossoverCenterAngularBandedPerturbation_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

theorem crossoverCenterAngularBandedPerturbation_sub (Z T : J → M) :
    crossoverCenterAngularBandedPerturbation (Z-T) =
      crossoverCenterAngularBandedPerturbation Z-crossoverCenterAngularBandedPerturbation T := by
  ext i j
  simp only [crossoverCenterAngularBandedPerturbation_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> ring

theorem ginibreBandedWithin_crossoverCenterAngularBandedPerturbation (Z : J → M) :
    ginibreBandedWithin (fun i j : I ↦ cyclicBlockDistance i.1 j.1) 1
      (crossoverCenterAngularBandedPerturbation Z) := by
  intro i j h
  change 1<cyclicBlockDistance i.1 j.1 at h
  have hD : j.1≠i.1 := by intro he; simp [he,cyclicBlockDistance_self] at h
  have hN : j.1≠i.1+1 := by
    intro he
    rw [he,← finRotate_apply] at h
    exact (not_le_of_gt h) (cyclicBlockDistance_finRotate_le _)
  simp only [crossoverCenterAngularBandedPerturbation_apply,hD,hN,and_false,ite_false,zero_add]

theorem norm_crossoverCenterAngularBandedPerturbation_apply_le (Z : J → M)
    (i j : I) :
    ‖crossoverCenterAngularBandedPerturbation Z i j‖ ≤ (1/3:ℝ)*ginibreMatrixOperatorNorm (Z i.1) := by
  let B := ginibreMatrixOperatorNorm (Z i.1)
  have hZ := norm_entry_le_ginibreMatrixOperatorNorm (Z i.1) i.2.2.2 j.2.2.2
  have hB : 0≤B := (norm_nonneg _).trans hZ
  have hI : ‖(1:M) i.2.2.1 j.2.2.1‖≤1 := by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hRow (c : ℂ) : ‖c*(1:M) i.2.2.1 j.2.2.1*Z i.1 i.2.2.2 j.2.2.2‖≤‖c‖*B := by
    rw [norm_mul,norm_mul]
    have h := mul_le_mul_of_nonneg_left hI (norm_nonneg c)
    rw [mul_one] at h
    exact mul_le_mul h hZ (norm_nonneg _) (norm_nonneg _)
  rw [crossoverCenterAngularBandedPerturbation_apply]
  refine (norm_add_le _ _).trans ?_
  have hD : ‖(if i.2.1=false ∧ j.2.1=false ∧ j.1=i.1 then
      (2/9:ℂ)*(1:M) i.2.2.1 j.2.2.1*Z i.1 i.2.2.2 j.2.2.2 else 0)‖≤(2/9:ℝ)*B := by
    split_ifs
    · simpa only [norm_div,Complex.norm_ofNat] using hRow (2/9)
    · simpa only [norm_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2/9) hB
  have hN : ‖(if i.2.1=false ∧ j.2.1=false ∧ j.1=i.1+1 then
      (1/9:ℂ)*(1:M) i.2.2.1 j.2.2.1*Z i.1 i.2.2.2 j.2.2.2 else 0)‖≤(1/9:ℝ)*B := by
    split_ifs
    · simpa only [norm_div,norm_one,Complex.norm_ofNat] using hRow (1/9)
    · simpa only [norm_zero] using mul_nonneg (by norm_num : (0:ℝ)≤1/9) hB
  exact (add_le_add hD hN).trans_eq (by ring)

end NHBandPoisson
