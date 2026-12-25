module

public import NHBandPoisson.GinibreRowConstraintCovariance

/-! The weighted constraint covariance dominates the Gram matrix of
the mean closing weight, with a factor equal to the number of sites. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem ginibreRowConstraint_gram_mean_le [Nonempty J] (E : J → Matrix I I ℂ) :
    let M := ((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)
    ((∑ i, (E i)ᴴ*E i)-(Fintype.card J:ℂ) • (Mᴴ*M)).PosSemidef := by
  intro M
  let L : ℂ := Fintype.card J
  have hL : L≠0 := by unfold L; exact_mod_cast Fintype.card_ne_zero
  have hLstar : conj L=L := by simp [L]
  have hSum : ∑ i, E i=L • M := by
    change ∑ i, E i=L • (L⁻¹ • ∑ i, E i)
    rw [smul_smul,mul_inv_cancel₀ hL,one_smul]
  have hSumAdj : (∑ i, (E i)ᴴ)=L • Mᴴ := by
    rw [← Matrix.conjTranspose_sum,hSum,Matrix.conjTranspose_smul,Complex.star_def,hLstar]
  have hConst : (∑ _ : J, Mᴴ*M)=L • (Mᴴ*M) := by
    simp only [Finset.sum_const,Finset.card_univ,L,Nat.cast_smul_eq_nsmul]
  have he : (∑ i, (E i-M)ᴴ*(E i-M))=(∑ i, (E i)ᴴ*E i)-L • (Mᴴ*M) := by
    simp only [Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib,
      ← Matrix.sum_mul,← Matrix.mul_sum,hSum,hSumAdj,Matrix.mul_smul,Matrix.smul_mul,hConst]
    abel
  rw [← he]
  exact Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_conjTranspose_mul_self _

theorem ginibreRowConstraintCovariance_ge_gram_mean [Nonempty J]
    (K : Matrix J J ℂ) (E : J → Matrix I I ℂ) {c : ℝ} (hc : 0≤c)
    (hK : (K-(c:ℂ) • 1).PosSemidef) :
    let M := ((Fintype.card J:ℂ)⁻¹) • (∑ i, E i)
    (gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E)-
      ((c:ℂ)*(Fintype.card J:ℂ)) • (Mᴴ*M)).PosSemidef := by
  intro M
  let A := ginibreRowConstraintMatrix E
  have hP : (((K-(c:ℂ) • 1) ⊗ₖ (1:Matrix I I ℂ))).PosSemidef :=
    hK.kronecker Matrix.PosSemidef.one
  have hH := hP.mul_mul_conjTranspose_same A
  have hLinear : ((K-(c:ℂ) • 1) ⊗ₖ (1:Matrix I I ℂ)) =
      (K ⊗ₖ (1:Matrix I I ℂ))-(c:ℂ) • ((1:Matrix J J ℂ) ⊗ₖ (1:Matrix I I ℂ)) := by
    ext x y
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hId : gaussianConstraintCovariance ((1:Matrix J J ℂ) ⊗ₖ (1:Matrix I I ℂ)) A =
      ∑ i, (E i)ᴴ*E i := by
    rw [show A=ginibreRowConstraintMatrix E from rfl,ginibreRowConstraintCovariance_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Matrix.one_apply_ne h.symm]
      · simp
  have hH' : (gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) A-
      (c:ℂ) • (∑ i, (E i)ᴴ*E i)).PosSemidef := by
    rw [hLinear,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hH
    change (gaussianConstraintCovariance _ A-(c:ℂ) • gaussianConstraintCovariance _ A).PosSemidef at hH
    rwa [hId] at hH
  have hG := (ginibreRowConstraint_gram_mean_le E).smul hc
  change ((c:ℂ) • ((∑ i, (E i)ᴴ*E i)-(Fintype.card J:ℂ) • (Mᴴ*M))).PosSemidef at hG
  rw [smul_sub,smul_smul] at hG
  have h := hH'.add hG
  rwa [sub_add_sub_cancel] at h

end NHBandPoisson
