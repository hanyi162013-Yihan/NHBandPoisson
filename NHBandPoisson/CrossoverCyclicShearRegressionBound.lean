module

public import NHBandPoisson.CrossoverShearRegressionCoefficient
public import NHBandPoisson.CrossoverCubicRegressionFilterBound
public import NHBandPoisson.CrossoverRankOneFlatSchurCovariance
public import NHBandPoisson.GinibreCyclicGaussianRowPrecision

/-! The positive reference's standardized cyclic covariance has uniformly
summable rows. The Gaussian return regression has the inverse square-root
site bound when the mean closing weight has a lower Gram bound. -/

@[expose] public noncomputable section

open Matrix ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Kronecker

namespace NHBandPoisson

set_option maxHeartbeats 6700000 in
theorem ginibreCyclicComplexRowCovariance_one_apply_filter {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) {n : ℕ} (hn : 1≤n)
    (i j : Fin (n+1)) :
    ginibreCyclicComplexRowCovariance n q 1 i j=
      (covariance (crossoverScalarFilterDual (crossoverScalarARWeight q (n+1)) i)
        (crossoverScalarFilterDual (crossoverScalarARWeight q (n+1)) j)
        (stdGaussian (EuclideanSpace ℝ (Fin (n+1)))):ℂ) := by
  let A := flatScorePrecision q (n+1)
  let T := cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 (n+1)
  let φ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ →+* Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hA : A.PosDef := posDef_flatScorePrecision hq hδ hδ' hBulk _
  have hInv : (φ A)⁻¹=φ A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),map_one]
  have hT := crossoverScalarAR_innovation_covariance hq hδ hδ' hBulk (by norm_num : (0:ℝ)<1) (n+1)
  change T*Tᴴ=(1:ℝ)⁻¹ • A⁻¹ at hT
  rw [inv_one,one_smul] at hT
  unfold ginibreCyclicComplexRowCovariance
  rw [inv_one,Complex.ofReal_one,one_smul]
  change (φ A)⁻¹ i j=_
  rw [hInv,← hT]
  change ((T*Tᴴ) i j:ℂ)=_
  rw [crossoverScalarFilterDual_covariance,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial,T,
    crossoverScalarAR_innovation_entry hq hδ hδ' hBulk (by omega : 2≤n+1)]

theorem sum_norm_ginibreCyclicComplexRowCovariance_one_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) {n : ℕ} (hn : 1≤n)
    (i : Fin (n+1)) :
    (∑ j,‖ginibreCyclicComplexRowCovariance n q 1 i j‖)≤(12/δ^2)^2 := by
  let w := crossoverScalarARWeight q (n+1)
  have hS := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk (Nat.succ_pos n) (Nat.zero_le (n+1))
  rw [Nat.Ico_zero_eq_range,pow_zero,mul_one,← Fin.sum_univ_eq_sum_range] at hS
  simp_rw [ginibreCyclicComplexRowCovariance_one_apply_filter hq hδ hδ' hBulk hn,
    Complex.norm_real,Real.norm_eq_abs]
  exact (sum_abs_crossoverScalarFilterDual_covariance_le w i).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS 2)

set_option maxHeartbeats 9400000 in
theorem norm_crossoverCyclicShearSiteRegression_scaled_le
    {k n : ℕ} (hk : 0<k) (hn : 1≤n) {q δ h M : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hh : 0<h) (hM : 0≤M)
    (E : Fin (n+1)→Matrix (Fin k) (Fin k) ℂ) (hE : ∀ j,‖E j‖≤M)
    (hGram : let B := ((Fintype.card (Fin (n+1)):ℂ)⁻¹) • (∑ i,E i)
      (h:ℂ) • 1≤Bᴴ*B) (i : Fin (n+1)) :
    ‖Real.sqrt (n+1:ℝ) • crossoverShearSiteRegression (ginibreCyclicComplexRowCovariance n q 1) E i‖≤
      ((12/δ^2)^2)*M/((3/2*h)*Real.sqrt (n+1:ℝ)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let K := ginibreCyclicComplexRowCovariance n q 1
  let C := gaussianConstraintCovariance (K ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)) (ginibreRowConstraintMatrix E)
  let L := (Fintype.card (Fin (n+1)):ℝ)
  let B := ((Fintype.card (Fin (n+1)):ℂ)⁻¹) • (∑ i,E i)
  let a : ℝ := 3/2
  let d := a*h
  have ha : 0<a := by norm_num [a]
  have hd : 0<d := mul_pos ha hh
  have hL : 0<L := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_,hK,_⟩ := ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk (by norm_num : (0:ℝ)<1) n
  have hK' : (K-(a:ℂ) • 1).PosSemidef := by simpa only [a,K,mul_one] using hK
  have h₁ : ((a*L:ℝ):ℂ) • (Bᴴ*B)≤C := by
    apply Matrix.le_iff.mpr
    simpa only [B,C,L,Complex.ofReal_mul,Complex.ofReal_natCast] using
      ginibreRowConstraintCovariance_ge_gram_mean K E ha.le hK'
  have h₂ : ((d*L:ℝ):ℂ) • 1≤((a*L:ℝ):ℂ) • (Bᴴ*B) := by
    apply Matrix.le_iff.mpr
    have hG : (Bᴴ*B-(h:ℂ) • 1).PosSemidef := Matrix.le_iff.mp hGram
    have hSmul := hG.smul (mul_nonneg ha.le hL.le)
    change (((a*L:ℝ):ℂ) • (Bᴴ*B-(h:ℂ) • 1)).PosSemidef at hSmul
    rw [smul_sub,smul_smul] at hSmul
    have he : ((a*L:ℝ):ℂ)*(h:ℂ)=((d*L:ℝ):ℂ) := by simp only [d,Complex.ofReal_mul]; ring
    rwa [he] at hSmul
  have hLo := h₂.trans h₁
  have hC : C.PosDef := by
    have hPos : (((d*L:ℝ):ℂ) • (1:Matrix (Fin k) (Fin k) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (α:=ℝ) (mul_pos hd hL)
    have hSum := hPos.add_posSemidef (Matrix.le_iff.mp hLo)
    rwa [add_comm,sub_add_cancel] at hSum
  simpa only [K,L,d,a,Fintype.card_fin,Nat.cast_succ] using
    norm_crossoverShearSiteRegression_scaled_le K E hd (sq_nonneg _) hM
      (sum_norm_ginibreCyclicComplexRowCovariance_one_le hq hδ hδ' hBulk hn) hE hC hLo i

end NHBandPoisson
