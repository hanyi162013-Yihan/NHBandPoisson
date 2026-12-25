module

public import NHBandPoisson.GinibreRowConstraintGramBound
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Normed

/-! A row-summable site covariance and a terminal covariance of
order the mesh size give coefficients of inverse square-root order
when the Gaussian endpoint is standardized. -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem norm_crossoverTerminalCovariance_inv_le [Nonempty I] (C : Matrix I I ℂ) (hC : C.PosDef)
    {d : ℝ} (hd : 0<d) (hLo : (d:ℂ) • 1≤C) :
    ‖C⁻¹‖≤d⁻¹ := by
  let M := Matrix I I ℂ
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  let a : Mˣ := Units.map (algebraMap ℂ M : ℂ→* M) (Units.mk0 (d:ℂ) hdC)
  let b : Mˣ := hC.isUnit.unit
  have ha : (a:M)=(d:ℂ) • 1 := Algebra.algebraMap_eq_smul_one _
  have hb : (b:M)=C := hC.isUnit.unit_spec
  have hinv : (↑a⁻¹:M)=(d⁻¹:ℝ) • 1 := by
    change algebraMap ℂ M (↑((Units.mk0 (d:ℂ) hdC)⁻¹):ℂ)=_
    rw [Units.val_inv_eq_inv_val,Units.val_mk0,Algebra.algebraMap_eq_smul_one,← Complex.ofReal_inv]
    rfl
  have ha₀ : 0≤(a:M) := by
    rw [ha]
    exact (Matrix.PosSemidef.one.smul hd.le).nonneg
  have h := CStarAlgebra.inv_le_inv (a:=a) (b:=b) ha₀
    (by rw [ha,hb]; exact hLo)
  rw [Matrix.coe_units_inv b,hb,hinv] at h
  calc
    ‖C⁻¹‖ ≤ ‖(d⁻¹:ℝ) • (1:M)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg h hC.inv.posSemidef.nonneg
    _ ≤ d⁻¹ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      rw [norm_one,mul_one]

def crossoverShearSiteRegression (K : Matrix J J ℂ) (E : J→Matrix I I ℂ) (i : J) :
    Matrix I I ℂ :=
  (gaussianConstraintRegression (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E)).submatrix
    (fun a ↦ (i,a)) id

omit [DecidableEq J] in
theorem crossoverShearSiteRegression_eq (K : Matrix J J ℂ) (E : J→Matrix I I ℂ) (i : J) :
    let C := gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E)
    crossoverShearSiteRegression K E i=(∑ j,K i j • E j)*C⁻¹ := by
  intro C
  ext a b
  unfold crossoverShearSiteRegression gaussianConstraintRegression
  simp only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.conjTranspose_apply,ginibreRowConstraintMatrix,starRingEnd_apply,
    star_star,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro v _ h
    simp [Matrix.one_apply_ne h.symm]
  · simp

set_option maxHeartbeats 6700000 in
theorem norm_crossoverShearSiteRegression_scaled_le [Nonempty I] [Nonempty J]
    (K : Matrix J J ℂ) (E : J→Matrix I I ℂ) {d H M : ℝ} (hd : 0<d)
    (hH : 0≤H) (hM : 0≤M)
    (hK : ∀ i,(∑ j,‖K i j‖)≤H) (hE : ∀ j,‖E j‖≤M)
    (hCov : (gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ))
      (ginibreRowConstraintMatrix E)).PosDef)
    (hLo : ((d*(Fintype.card J:ℝ):ℝ):ℂ) • 1≤
      gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E))
    (i : J) :
    ‖Real.sqrt (Fintype.card J:ℝ) • crossoverShearSiteRegression K E i‖≤
      H*M/(d*Real.sqrt (Fintype.card J:ℝ)) := by
  let L := (Fintype.card J:ℝ)
  let C := gaussianConstraintCovariance (K ⊗ₖ (1:Matrix I I ℂ)) (ginibreRowConstraintMatrix E)
  have hL : 0<L := Nat.cast_pos.2 Fintype.card_pos
  have hs := Real.sqrt_pos.2 hL
  have hInv : ‖C⁻¹‖≤(d*L)⁻¹ := norm_crossoverTerminalCovariance_inv_le C hCov (mul_pos hd hL) hLo
  have hSite : ‖∑ j,K i j • E j‖≤H*M := by
    calc
      _ ≤ ∑ j,‖K i j • E j‖ := norm_sum_le _ _
      _ ≤ ∑ j,‖K i j‖*M := by simp only [norm_smul]; gcongr; exact hE _
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hK i) hM
  change ‖Real.sqrt L • crossoverShearSiteRegression K E i‖≤_
  rw [crossoverShearSiteRegression_eq,norm_smul,Real.norm_of_nonneg hs.le]
  calc
    _ ≤ Real.sqrt L*((H*M)*(d*L)⁻¹) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul hSite hInv (norm_nonneg _) (mul_nonneg hH hM))) hs.le
    _ = _ := by
      change Real.sqrt L*(H*M*(d*L)⁻¹)=H*M/(d*Real.sqrt L)
      field_simp [hd.ne',hL.ne',hs.ne']
      rw [Real.sq_sqrt hL.le]
      ring

end NHBandPoisson
