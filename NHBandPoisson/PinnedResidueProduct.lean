module

public import NHBandPoisson.ResidueProjectorTrace
public import NHBandPoisson.PinnedResolventKernel
public import NHBandPoisson.BoxResolventTranspose

/-! The simple spectral projector is the outer product of the two pinned
vectors, divided by their pairing. -/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem spectralResidueProjector_diag_ne_zero (A : BandMatrix W ℓ) {z : ℂ}
    (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z) (a : Site W ℓ)
    (hA : (principalMinor (shiftedBandMatrix A z) a).det≠0) :
    spectralResidueProjector A z a a≠0 := by
  rw [spectralResidueProjector_diag]
  exact div_ne_zero ((eval_principalMinor_charpoly_ne_zero_iff A a z).mpr hA)
    (eval_derivative_ne_zero_of_root_separable hSep hz)

theorem spectralResidueProjector_transpose (A : BandMatrix W ℓ) (z : ℂ) :
    spectralResidueProjector Aᵀ z=(spectralResidueProjector A z)ᵀ := by
  simp [spectralResidueProjector,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.adjugate_transpose]

theorem spectralResidueProjector_entry_eq_pinnedColumn (A : BandMatrix W ℓ) {z : ℂ}
    (hz : A.charpoly.IsRoot z) (a x y : Site W ℓ)
    (hA : (principalMinor (shiftedBandMatrix A z) a).det≠0) :
    spectralResidueProjector A z x y =
      spectralResidueProjector A z a y*pinnedRowCandidate A z a x := by
  let P := spectralResidueProjector A z
  let v := P.col y
  have hv := spectralResidueProjector_apply_isEigenvector A hz (Pi.single y 1)
  change A *ᵥ (P *ᵥ Pi.single y 1) = z • (P *ᵥ Pi.single y 1) at hv
  simp only [Matrix.mulVec_single,MulOpposite.op_one,one_smul] at hv
  have hV : shiftedBandMatrix A z *ᵥ v=0 := by
    unfold shiftedBandMatrix v
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hv,sub_self]
  have h := eq_smul_pinnedRowCandidate_of_retainedEquations A z a hA v (fun j _ ↦ by rw [hV]; rfl)
  change P x y=P a y*pinnedRowCandidate A z a x
  exact congrFun h x

theorem spectralResidueProjector_entry_eq_pinnedProduct (A : BandMatrix W ℓ) {z : ℂ}
    (hz : A.charpoly.IsRoot z) (a x y : Site W ℓ)
    (hA : (principalMinor (shiftedBandMatrix A z) a).det≠0) :
    spectralResidueProjector A z x y =
      spectralResidueProjector A z a a*pinnedRowCandidate A z a x*pinnedRowCandidate Aᵀ z a y := by
  have hT : (principalMinor (shiftedBandMatrix Aᵀ z) a).det≠0 := by
    rw [shiftedBandMatrix_transpose]
    change ((principalMinor (shiftedBandMatrix A z) a)ᵀ).det≠0
    rw [Matrix.det_transpose]
    exact hA
  have hzT : Aᵀ.charpoly.IsRoot z := by simpa only [Matrix.charpoly_transpose] using hz
  rw [spectralResidueProjector_entry_eq_pinnedColumn A hz a x y hA]
  have h := spectralResidueProjector_entry_eq_pinnedColumn Aᵀ hzT a y a hT
  simp only [spectralResidueProjector_transpose,Matrix.transpose_apply] at h
  rw [h]
  ring

theorem spectralResidueProjector_entry_eq_pinnedProduct_div (A : BandMatrix W ℓ) {z : ℂ}
    (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z) (a x y : Site W ℓ)
    (hA : (principalMinor (shiftedBandMatrix A z) a).det≠0) :
    spectralResidueProjector A z x y =
      (pinnedRowCandidate A z a x*pinnedRowCandidate Aᵀ z a y) /
        (∑ j, pinnedRowCandidate A z a j*pinnedRowCandidate Aᵀ z a j) := by
  let P := spectralResidueProjector A z
  let R := pinnedRowCandidate A z a
  let L := pinnedRowCandidate Aᵀ z a
  let S := ∑ j, R j*L j
  have hEq (u v : Site W ℓ) : P u v=P a a*(R u*L v) := by
    simpa only [mul_assoc] using spectralResidueProjector_entry_eq_pinnedProduct A hz a u v hA
  have hTrace : P a a*S=1 := by
    unfold S
    rw [Finset.mul_sum]
    simp_rw [← hEq]
    exact spectralResidueProjector_trace A hSep hz
  have hS : S≠0 := fun h ↦ by simp [h] at hTrace
  have hDiag : P a a=S⁻¹ := by
    calc
      _ = P a a*(S*S⁻¹) := by rw [mul_inv_cancel₀ hS,mul_one]
      _ = _ := by rw [← mul_assoc,hTrace,one_mul]
  change P x y=R x*L y/S
  rw [hEq,hDiag,div_eq_mul_inv,mul_comm]

theorem pinnedRowCandidate_repin (A : BandMatrix W ℓ) {z : ℂ}
    (hSep : A.charpoly.Separable) (hz : A.charpoly.IsRoot z) (a i : Site W ℓ)
    (ha : (principalMinor (shiftedBandMatrix A z) a).det≠0)
    (hi : (principalMinor (shiftedBandMatrix A z) i).det≠0) (j : Site W ℓ) :
    pinnedRowCandidate A z i j*pinnedRowCandidate A z a i=pinnedRowCandidate A z a j := by
  let p := spectralResidueProjector A z a a
  have hp : p≠0 := spectralResidueProjector_diag_ne_zero A hSep hz a ha
  have h₁ : spectralResidueProjector A z j a=p*pinnedRowCandidate A z a j :=
    spectralResidueProjector_entry_eq_pinnedColumn A hz a j a ha
  have h₂ : spectralResidueProjector A z i a=p*pinnedRowCandidate A z a i :=
    spectralResidueProjector_entry_eq_pinnedColumn A hz a i a ha
  have h₃ := spectralResidueProjector_entry_eq_pinnedColumn A hz i j a hi
  rw [h₁,h₂] at h₃
  apply mul_left_cancel₀ hp
  rw [h₃]
  ring

end NHBandPoisson
