module

public import NHBandPoisson.CrossoverPhysicalCausalResidual

/-! The physical cut residual agrees with the pinned source formula at
every pair of sites. This includes the exceptional cuts, which affect
the trace even when their Hilbert–Schmidt contribution vanishes. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J×F) F ℂ
local notation "N" => J×P
local notation "W" => Matrix P P ℂ
local notation "U₀" => Matrix (J×F) (J×F) ℂ

def ginibreRingCausalSpatialBlock (B : Matrix N N ℂ) (i j : J) : W :=
  B.submatrix (Prod.mk i) (Prod.mk j)

theorem ginibreRingCausalSpatialBlock_mul (A B : Matrix N N ℂ) (i j : J) :
    ginibreRingCausalSpatialBlock (A*B) i j=
      ∑ s,ginibreRingCausalSpatialBlock A i s*ginibreRingCausalSpatialBlock B s j := by
  ext a b
  simp only [ginibreRingCausalSpatialBlock,Matrix.submatrix_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]

theorem ginibreRingAmbientFlagMean_apply_weight
    (Q : V) (T : M) (i j : J) (a b : F) :
    let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
    ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q T (i,a) (j,b)=
      ginibreRingOrdinaryWeight i j*
        (ginibreRingBlockRows Q i*T*C⁻¹*(ginibreRingBlockRows Q j)ᴴ) a b := by
  intro C
  unfold ginibreAmbientFlagMean
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · have hEq : ginibreRingAmplitudeBlock (k:=k+1) i*(Q*T)*(C⁻¹*Qᴴ*ginibreRingAmplitudeActive i)=
      ginibreRingAmplitudeBlock (k:=k+1) i*((Q*T*C⁻¹*Qᴴ)*ginibreRingAmplitudeActive i) := by
      simp only [Matrix.mul_assoc]
    change (ginibreRingAmplitudeBlock (k:=k+1) i*(Q*T)*(C⁻¹*Qᴴ*ginibreRingAmplitudeActive i) : U₀) (i,a) (j,b)=_
    rw [hEq,ginibreRingAmplitudeActive,ginibreRingAmplitudeBlock,Matrix.diagonal_mul,Matrix.mul_diagonal,
      ite_eq_left rfl,one_mul,mul_comm]
    congr 1
  · intro p _ hp
    rw [Matrix.mul_assoc (ginibreRingAmplitudeBlock p),ginibreRingAmplitudeBlock,Matrix.diagonal_mul,
      ite_eq_right (Ne.symm hp),zero_mul]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

theorem ginibreRingCausalSpatialBlock_residual (Q : V) (T D : M) (ε : ℝ) (i j : J) :
    let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
    ginibreRingCausalSpatialBlock (ginibreRingResidualBySite Q T D ε) i j =
      (if i=j then (1:M) ⊗ₖ ((ε:ℂ) • D) else 0)-
        ginibreRingOrdinaryWeight i j •
          ((ginibreRingBlockRows Q i*T*C⁻¹*(ginibreRingBlockRows Q j)ᴴ) ⊗ₖ (1:M)) := by
  intro C
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [ginibreRingCausalSpatialBlock,ginibreRingResidualBySite,Matrix.submatrix_apply,
    ginibreRingResidualBlock,Equiv.prodAssoc_symm_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply,
    ginibreRingAmbientFlagMean_apply_weight,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  congr 1
  by_cases h : i=j
  · subst j
    simp only [ite_true,Matrix.one_apply,Prod.mk.injEq,true_and,Matrix.kroneckerMap_apply,
      Matrix.smul_apply,smul_eq_mul]
  · rw [ite_eq_right h,Matrix.zero_apply,Matrix.one_apply_ne (fun he ↦ h (congrArg Prod.fst he)),zero_mul]

set_option maxHeartbeats 5500000 in
theorem ginibreRingCausalSpatialBlock_physical_pinned_source
    (Q : V) (T D : M) (ε : ℝ) (i j : J) :
    let A (s : J) := ginibreRingBlockRows Q s ⊗ₖ (1:M)
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    ginibreRingCausalSpatialBlock
      (ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q) i j =
      A i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G ((ε:ℂ) • D) T 0 i j*(A j)⁻¹ := by
  intro A G
  let C := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
  let F₀ (s : J) := ginibreRingBlockRows Q s
  let Z := (1:M) ⊗ₖ ((ε:ℂ) • D)
  let H (s : J) := (F₀ i*T*C⁻¹*(F₀ s)ᴴ) ⊗ₖ (1:M)
  let U (s : J) := if j < s then A s*(A j)⁻¹ else (0:W)
  have hC : C=∑ s, ginibreRingOrdinaryWeight i s • G s := by
    unfold C flagConstraintCovariance ginibreRingAmplitudeActive G
    rw [show Matrix.diagonal (fun p : J×F ↦ ginibreRingOrdinaryWeight i p.1)=
        ∑ s,ginibreRingOrdinaryWeight i s •
          Matrix.diagonal (fun p : J×F ↦ if p.1=s then (1:ℂ) else 0) by
      ext p r
      by_cases h : p=r
      · subst r
        simp only [Matrix.diagonal_apply_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
          Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      · simp only [Matrix.diagonal_apply_ne _ h,Matrix.sum_apply,Matrix.smul_apply,smul_zero,Finset.sum_const_zero]]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun X : M ↦ ginibreRingOrdinaryWeight i s • X)
      (ginibreRingAmplitudeBlock_crossGram Q Q s)
  have hTransfer (s : J) : ginibreRingCausalSpatialBlock (ginibreRingCutAmplitudeTransfer Q) s j=U s := by
    ext a b
    by_cases h : j < s
    · simp only [ginibreRingCausalSpatialBlock,ginibreRingCutAmplitudeTransfer,Matrix.submatrix_apply,
        ite_eq_left h,U]
      rfl
    · simp only [ginibreRingCausalSpatialBlock,ginibreRingCutAmplitudeTransfer,Matrix.submatrix_apply,
        ite_eq_right h,U,Matrix.zero_apply]
  rw [ginibreRingCausalSpatialBlock_mul]
  simp_rw [ginibreRingCausalSpatialBlock_residual,hTransfer]
  change ∑ s,((if i=s then Z else 0)-ginibreRingOrdinaryWeight i s • H s)*U s=_
  simp only [Matrix.sub_mul,Finset.sum_sub_distrib,Matrix.smul_mul]
  have hD : (∑ s,(if i=s then Z else 0)*U s)=(if j < i then A i*Z*(A j)⁻¹ else 0) := by
    simp only [ite_mul,Matrix.zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,U]
    by_cases h : j < i
    · rw [ite_eq_left h,ite_eq_left h,← Matrix.mul_assoc Z]
      have hComm : Z*A i=A i*Z := by
        unfold Z A
        simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
      rw [hComm]
    · simp only [ite_eq_right h,Matrix.mul_zero]
  have hH (s : J) : H s*U s=
      A i*(if j < s then (T*C⁻¹*G s) ⊗ₖ (1:M) else 0)*(A j)⁻¹ := by
    by_cases h : j < s
    · rw [show U s=A s*(A j)⁻¹ from ite_eq_left h,ite_eq_left h,← Matrix.mul_assoc]
      unfold H A F₀ G
      rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    · rw [show U s=(0:W) from ite_eq_right h,ite_eq_right h,Matrix.mul_zero,Matrix.mul_zero,Matrix.zero_mul]
  rw [hD]
  simp_rw [hH]
  rw [show (if j < i then A i*Z*(A j)⁻¹ else 0)=A i*(if j < i then Z else 0)*(A j)⁻¹ by
    split_ifs <;> simp only [Matrix.mul_zero,Matrix.zero_mul]]
  simp only [crossoverPinnedSourceEntry,Pi.zero_apply,zero_smul,sub_zero,← Matrix.smul_mul,
    ← Matrix.sum_mul,← Matrix.sub_mul,hC]
  congr 1
  rw [Matrix.mul_sub,Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul,Matrix.smul_mul]

end NHBandPoisson
