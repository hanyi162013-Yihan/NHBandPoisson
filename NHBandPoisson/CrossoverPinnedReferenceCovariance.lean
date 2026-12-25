module

public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.CrossoverRankOneReferenceProfile
public import NHBandPoisson.CrossoverRankOneReferenceEnergyMoments

/-! The pinned scalar reference is a centered Gaussian with a
uniform inverse-width covariance bound, including after the
coordinate embedding used by the scalar tilt estimates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Matrix ProbabilityTheory

namespace NHBandPoisson

def crossoverFilteredInnovationMatrix {L : ℕ} (e : Equiv.Perm (Fin L)) (w : ℕ → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  ∑ j ∈ Finset.range L, w j • (e^j).permMatrix ℝ

theorem crossoverFilteredInnovationMatrix_mulVec {L : ℕ} (e : Equiv.Perm (Fin L)) (w : ℕ → ℝ)
    (x : Fin L → ℝ) :
    crossoverFilteredInnovationMatrix e w *ᵥ x=crossoverFilteredInnovation e (Finset.range L) w x := by
  rw [crossoverFilteredInnovationMatrix,Matrix.sum_mulVec]
  ext i
  simp only [Matrix.smul_mulVec,Matrix.permMatrix_mulVec,Finset.sum_apply,crossoverFilteredInnovation,
    Pi.smul_apply,smul_eq_mul,Function.comp_apply]

theorem crossoverFilteredInnovationMatrix_conjTranspose {L : ℕ}
    (e : Equiv.Perm (Fin L)) (w : ℕ → ℝ) :
    (crossoverFilteredInnovationMatrix e w)ᴴ=crossoverFilteredInnovationMatrix e⁻¹ w := by
  simp only [crossoverFilteredInnovationMatrix,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    star_trivial,Matrix.conjTranspose_permMatrix,inv_pow]

set_option maxHeartbeats 1800000 in
theorem posSemidef_crossoverFilteredInnovation_covariance_le {L : ℕ}
    (e : Equiv.Perm (Fin L)) (w : ℕ → ℝ) {W P : ℝ} (hW : 0<W)
    (hP : (∑ j ∈ Finset.range L, |w j|)≤P) :
    let A := (Real.sqrt W)⁻¹ • crossoverFilteredInnovationMatrix e w
    ((P^2/W) • (1:Matrix (Fin L) (Fin L) ℝ)-A*Aᴴ).PosSemidef := by
  intro A
  let B := crossoverFilteredInnovationMatrix e w
  have hA : (A*Aᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨((Matrix.PosSemidef.one.smul (div_nonneg (sq_nonneg P) hW.le)).isHermitian).sub hA.isHermitian,?_⟩
  intro x
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub]
  apply sub_nonneg.mpr
  rw [← Matrix.mulVec_mulVec]
  have hForm : x ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ x)) = ∑ i, ((Aᴴ *ᵥ x) i)^2 := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold dotProduct
    simp only [pow_two]
  rw [hForm,Matrix.smul_mulVec,Matrix.one_mulVec, dotProduct_smul]
  simp_rw [A,Matrix.conjTranspose_smul,star_trivial,crossoverFilteredInnovationMatrix_conjTranspose,
    Matrix.smul_mulVec,crossoverFilteredInnovationMatrix_mulVec,Pi.smul_apply,smul_eq_mul,mul_pow,
    inv_pow,Real.sq_sqrt hW.le,← Finset.mul_sum]
  unfold dotProduct
  simp_rw [← pow_two]
  have hWts : (∑ j ∈ Finset.range L, |w j|)^2≤P^2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hP 2
  calc
    _ ≤ W⁻¹*((∑ j ∈ Finset.range L, |w j|)^2*(∑ i, (x i)^2)) :=
      mul_le_mul_of_nonneg_left (sum_sq_crossoverFilteredInnovation_le e⁻¹ w x) (inv_nonneg.mpr hW.le)
    _ ≤ W⁻¹*(P^2*(∑ i, (x i)^2)) := by gcongr
    _ = _ := by ring

theorem exists_crossoverPinnedReferenceCovariance {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W) (l : ℕ) :
    let J := Fin (l+1)
    let C := (24/δ^2)^2/W
    let ν := crossoverGaussianBlockLaw (l+1)
    let F (x : J → ℝ) : EuclideanSpace ℝ (J×Unit) :=
      toLp 2 (fun i ↦ crossoverRankOneScalarReference q W x i.1)
    ∃ S : Matrix (J×Unit) (J×Unit) ℝ,
      S.PosSemidef ∧ (C • (1:Matrix (J×Unit) (J×Unit) ℝ)-S).PosSemidef ∧
      ν.map F=multivariateGaussian 0 S := by
  intro J C ν F
  let w := crossoverScalarARWeight q (l+1)
  let w' := crossoverPinnedScalarFilter (l+1) w
  let e := (finRotate (l+1)).symm
  let A := (Real.sqrt W)⁻¹ • crossoverFilteredInnovationMatrix e w'
  let R := A.submatrix (Prod.fst : J×Unit → J) id
  let S := R*Rᴴ
  have hWts : (∑ j ∈ Finset.range (l+1), |w' j|)≤24/δ^2 := by
    have h := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hBulk (Nat.succ_pos l) (Nat.zero_le (l+1))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos l) w).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))
  have hCov := posSemidef_crossoverFilteredInnovation_covariance_le e w' hW hWts
  have hS : S=(A*Aᴴ).submatrix (Prod.fst : J×Unit → J) Prod.fst := by
    ext i j
    simp [S,R,Matrix.mul_apply]
  have hinj : Function.Injective (Prod.fst : J×Unit → J) := fun _ _ h ↦ Prod.ext h (Subsingleton.elim _ _)
  refine ⟨S,Matrix.posSemidef_self_mul_conjTranspose R,?_,?_⟩
  · have h := hCov.submatrix (Prod.fst : J×Unit → J)
    change (((C • (1:Matrix J J ℝ)-A*Aᴴ)).submatrix (Prod.fst : J×Unit → J) Prod.fst).PosSemidef at h
    have hOne : (1:Matrix J J ℝ).submatrix (Prod.fst : J×Unit → J) Prod.fst=1 :=
      Matrix.submatrix_one _ hinj
    simp only [Matrix.submatrix_sub,Matrix.submatrix_smul] at h
    change (C • (1:Matrix J J ℝ).submatrix (Prod.fst : J×Unit → J) Prod.fst -
      (A*Aᴴ).submatrix (Prod.fst : J×Unit → J) Prod.fst).PosSemidef at h
    rwa [hOne,← hS] at h
  · let T := rectangularEuclideanLinear R
    let H := MeasurableEquiv.toLp 2 (J → ℝ)
    have hMap : ν.map H=stdGaussian (EuclideanSpace ℝ J) := map_pi_eq_stdGaussian
    have hF : F=T ∘ H := by
      funext x
      apply WithLp.ofLp_injective
      funext i
      change crossoverRankOneScalarReference q W x i.1=(R *ᵥ x) i
      change crossoverRankOneScalarReference q W x i.1=(A *ᵥ x) i.1
      unfold A
      rw [Matrix.smul_mulVec,crossoverFilteredInnovationMatrix_mulVec,Pi.smul_apply,smul_eq_mul]
      rw [crossoverRankOneScalarReference,crossoverRankOneReferenceIncrement]
      change crossoverFilteredInnovation e (Finset.range (l+1)) w' x i.1/Real.sqrt W=_
      rw [div_eq_inv_mul]
    rw [hF,← Measure.map_map T.continuous.measurable H.measurable,hMap]
    exact map_stdGaussian_rectangularEuclideanLinear R

end NHBandPoisson
