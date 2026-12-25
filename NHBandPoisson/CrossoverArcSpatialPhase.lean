module

public import NHBandPoisson.CrossoverArcSpatialRedistribution
public import NHBandPoisson.CrossoverRankOneSchurPhase

/-! The ordinary factors may use different sources at every site.
The common rank-one Haar phase still cancels from the spatial integrand. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {L m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (Fin m) (Fin m) ℂ
local notation "U" => ComplexUnitary F

theorem ginibreFormalSpatialFactoredDeterminant_opposite_scalar
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ)
    (n : ℕ) (x y : J→M) {c : ℂ} (hc : c≠0) :
    ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
      (fun i ↦ c • x i) (fun i ↦ c⁻¹ • y i)=
    ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n x y := by
  have hS := ginibreFormalFactoredDeterminant_opposite_scalar D z E B w 0 x y hc
  simp only [ginibreFormalFactoredDeterminant,pow_zero,Finset.prod_const_one,mul_one] at hS
  have hO (i : J) : (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (a i) (fun j ↦ w j i) i
      (fun j ↦ c • x j) (fun j ↦ c⁻¹ • y j)).det =
      (ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (a i) (fun j ↦ w j i) i x y).det := by
    unfold ginibreFormalOrdinaryMatrix
    refine Eq.trans (congrArg Matrix.det ?_) (det_crossover_fromBlocks_opposite_scalar _ _ _ _ hc)
    ext (j|j) (k|k)
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,mul_neg]
    · simp only [Matrix.fromBlocks_apply₂₁,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ c⁻¹,← Finset.mul_sum]
    · rfl
  simp only [ginibreFormalSpatialFactoredDeterminant,hS,hO]

theorem ginibreFormalSpatialFactoredDeterminant_rankOne_phaseInvariant
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ)
    (n : ℕ) (x : J→M) (y : J→U) (u : U) :
    ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
      (fun i ↦ x i*(u*y i).val) (fun i ↦ (u*y i).valᴴ)=
    ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
      (fun i ↦ x i*(y i).val) (fun i ↦ (y i).valᴴ) := by
  let c := u.val 0 0
  have hu : u.val=c • (1:M) := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,c]
  have hc₀ : ‖c‖=1 := norm_ginibreRankOneUnitary_entry u
  have hc : c≠0 := by intro h; rw [h,norm_zero] at hc₀; norm_num at hc₀
  have hStar : star c=c⁻¹ := by
    apply (mul_right_inj' hc).mp
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc₀,one_pow,
      Complex.ofReal_one,mul_inv_cancel₀ hc]
  have hUpper (i : J) : x i*((u*y i).val)=c • (x i*(y i).val) := by
    change x i*(u.val*(y i).val)=_
    rw [hu,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have hLower (i : J) : ((u*y i).val)ᴴ=c⁻¹ • (y i).valᴴ := by
    change (u.val*(y i).val)ᴴ=_
    rw [hu,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.mul_smul,Matrix.mul_one,hStar]
  simp only [hUpper,hLower,ginibreFormalSpatialFactoredDeterminant_opposite_scalar _ _ _ _ _ _ _ _ _ hc]

end NHBandPoisson
