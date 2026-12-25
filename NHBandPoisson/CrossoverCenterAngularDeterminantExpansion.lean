module

public import NHBandPoisson.CrossoverCenterAngularBanded
public import NHBandPoisson.CrossoverCenterAngularEdgeTrace
public import NHBandPoisson.GinibreNormalCompressionCore

/-! The angular-only center determinant has a quadratic trace-log
expansion whose error is the maximum increment times the total
quadratic variation, uniformly in the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ

set_option maxHeartbeats 7800000 in
theorem exists_crossoverCenterAngularDeterminant_quadratic_error (k : ℕ) (hk : 0<k) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧
      ∀ (l : ℕ) (Y : Fin (l+1)→M[k]) {ρ : ℝ}, 0≤ρ → ρ≤ε →
      (∀ i, ginibreMatrixOperatorNorm (Y i)≤ρ) →
      let V (i : Fin (l+1)) := ginibreMatrixExponential ((-Complex.I) • Y i)
      let A := ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k])
      let D := crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0
      let B := crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i)
      let Q := crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)
      ∃ z : ℂ, D.det=A.det*Complex.exp z ∧
        ‖z-((A⁻¹*B).trace+crossoverEdgeTraceLogCoefficient A B Q)‖≤
          C*ρ*∑ i, ginibreMatrixOperatorNorm (Y i)^2 := by
  let F := Bool × (Fin k × Fin k)
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let K : ℝ := 40
  let H : ℝ := 10
  let q : ℝ := Fintype.card F
  let ε := min 1 (2*(K*(3*q*H)))⁻¹
  let C := 18*q^3*(K*H)^3+3*q^2*(K*H)+4*q^2*(K*H)^2
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have hK : 0<K := by unfold K; norm_num
  have hH : 0<H := by unfold H; norm_num
  have hC : 0≤C := by unfold C; positivity
  have hKq : 0<K*(3*q*H) := by positivity
  have hε : 0<ε := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  refine ⟨C,ε,hC,hε,?_⟩
  intro l Y ρ hρ hε' hY V A D B Q
  let J := Fin (l+1)
  let e := crossoverCenterAngularBlockEquiv k l
  let a (i : J) : ℝ := ginibreMatrixOperatorNorm (Y i)
  let X₁ (i : J) : M[k] := (-Complex.I) • Y i
  let X₂ (i : J) : M[k] := (-(1/2):ℂ) • Y i^2
  let R : J→M[k] := V-1-(X₁+X₂)
  let A₀ := A.submatrix e e
  let B₀ := crossoverCenterAngularBandedPerturbation X₁
  let Q₀ := crossoverCenterAngularBandedPerturbation X₂
  let R₀ := crossoverCenterAngularBandedPerturbation R
  have hρ₁ : ρ≤1 := hε'.trans (min_le_left _ _)
  have hNonneg (i : J) : 0≤a i := by
    open scoped Matrix.Norms.Operator in
    exact norm_nonneg (Y i)
  have ha (i : J) : 0≤a i ∧ a i≤ρ := ⟨hNonneg i, hY i⟩
  have hNormAdd (M N : M[k]) : ginibreMatrixOperatorNorm (M+N)≤
      ginibreMatrixOperatorNorm M+ginibreMatrixOperatorNorm N := by
    open scoped Matrix.Norms.Operator in
    exact norm_add_le M N
  have hX₁ (i : J) : ginibreMatrixOperatorNorm (X₁ i)=a i := by
    open scoped Matrix.Norms.Operator in
    simp only [X₁,a, ginibreMatrixOperatorNorm, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hX₂ (i : J) : ginibreMatrixOperatorNorm (X₂ i)≤a i^2/2 := by
    open scoped Matrix.Norms.Operator in
    unfold X₂ a ginibreMatrixOperatorNorm
    rw [norm_smul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
  have hR (i : J) : ginibreMatrixOperatorNorm (R i)≤4*a i^3 := by
    have h := ginibreCenterAngularPhase_sub_quadratic_le hk (Y i) ((ha i).2.trans hρ₁)
    have he : R i=V i-(1+X₁ i-(1/2:ℝ) • Y i^2) := by
      change V i-1-(X₁ i+X₂ i)=_
      simp only [X₂,neg_smul,← Complex.coe_smul, Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      abel
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_three])
      (pow_nonneg (hNonneg i) 3))
  have hV (i : J) : ginibreMatrixOperatorNorm ((V-1) i)≤6*a i := by
    have he : (V-1) i = (X₁ i+X₂ i)+R i := by unfold R; simp only [Pi.sub_apply, Pi.add_apply]; abel
    have h₁ := (ha i).1
    have h₂ := (ha i).2.trans hρ₁
    have hsq : a i^2≤a i := by rw [pow_two]; exact mul_le_of_le_one_right h₁ h₂
    have hcub : a i^3≤a i^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) h₂
    rw [he]
    refine (hNormAdd _ _).trans ((add_le_add ((hNormAdd _ _).trans (add_le_add (hX₁ i).le (hX₂ i)))
      (hR i)).trans ?_)
    nlinarith only [hsq,hcub,h₁]
  have hXR (i : J) : ginibreMatrixOperatorNorm ((X₂+R) i)≤5*a i^2 := by
    have hcub : a i^3≤a i^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) ((ha i).2.trans hρ₁)
    change ginibreMatrixOperatorNorm (X₂ i+R i)≤_
    exact (hNormAdd _ _).trans ((add_le_add (hX₂ i) (hR i)).trans (by
      nlinarith only [hcub,sq_nonneg (a i)]))
  have hP : B₀+Q₀+R₀ = crossoverCenterAngularBandedPerturbation (V-1) := by
    unfold B₀ Q₀ R₀ R
    rw [← crossoverCenterAngularBandedPerturbation_add, ← crossoverCenterAngularBandedPerturbation_add]
    congr 1
    abel
  have hC₀ : Q₀+R₀ = crossoverCenterAngularBandedPerturbation (X₂+R) :=
    (crossoverCenterAngularBandedPerturbation_add _ _).symm
  have hFlat := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)
  obtain ⟨hUnit,hInv⟩ := ginibreKronecker_one_det_inv
    (F:=Fin k × Fin k) (ginibreFlatAugmentedSiteEdge (l+1) 0) hFlat.1
  have hA₀ : IsUnit A₀.det := by
    unfold A₀
    rw [Matrix.det_submatrix_equiv_self]
    exact hUnit
  have hInv₀ : ‖A₀⁻¹‖≤K := by
    unfold A₀
    rw [Matrix.inv_submatrix_equiv, ginibreL2OperatorNorm_submatrix_equiv]
    change ‖(ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P[k]))⁻¹‖≤K
    rw [hInv]
    exact (l2_norm_ginibreKronecker_one_le _).trans (hFlat.2.trans (by unfold K; norm_num))
  have hSmall : K*(3*q*H*ρ)≤1/2 := by
    calc
      _ = (K*(3*q*H))*ρ := by ring
      _ ≤ (K*(3*q*H))*(2*(K*(3*q*H)))⁻¹ := mul_le_mul_of_nonneg_left (hε'.trans (min_le_right _ _)) hKq.le
      _ = _ := by field_simp [hKq.ne']
  have hBand₁ := ginibreBandedWithin_crossoverCenterAngularBandedPerturbation (V-1)
  have hBand₂ := ginibreBandedWithin_crossoverCenterAngularBandedPerturbation (X₂+R)
  rw [← hP] at hBand₁
  rw [← hC₀] at hBand₂
  have hEntry₁ (i j : J×F) : ‖(B₀+Q₀+R₀) i j‖≤H*a i.1 := by
    rw [hP]
    refine (norm_crossoverCenterAngularBandedPerturbation_apply_le _ i j).trans ?_
    refine (mul_le_mul_of_nonneg_left (hV i.1) (by norm_num : (0:ℝ)≤1/3)).trans ?_
    unfold H
    linarith only [hNonneg i.1]
  have hEntry₂ (i j : J×F) : ‖B₀ i j‖≤H*a i.1 := by
    refine (norm_crossoverCenterAngularBandedPerturbation_apply_le X₁ i j).trans ?_
    rw [hX₁]
    unfold H
    linarith only [hNonneg i.1]
  have hEntry₃ (i j : J×F) : ‖(Q₀+R₀) i j‖≤H*(a i.1)^2 := by
    rw [hC₀]
    refine (norm_crossoverCenterAngularBandedPerturbation_apply_le _ i j).trans ?_
    refine (mul_le_mul_of_nonneg_left (hXR i.1) (by norm_num : (0:ℝ)≤1/3)).trans ?_
    unfold H
    linarith only [sq_nonneg (a i.1)]
  have hEntry₄ (i j : J×F) : ‖R₀ i j‖≤H*(a i.1)^3 := by
    refine (norm_crossoverCenterAngularBandedPerturbation_apply_le R i j).trans ?_
    refine (mul_le_mul_of_nonneg_left (hR i.1) (by norm_num : (0:ℝ)≤1/3)).trans ?_
    unfold H
    linarith only [pow_nonneg (hNonneg i.1) 3]
  obtain ⟨z,hDet,hErr⟩ := exists_crossoverBlockPeriodicQuadraticDeterminant
    (L:=l+1) (J:=F) A₀ B₀ Q₀ R₀ hA₀ a (K:=K) (D:=H) (ρ:=ρ)
    hK.le hH.le hρ ha hInv₀ hSmall hBand₁
    (ginibreBandedWithin_crossoverCenterAngularBandedPerturbation X₁)
    hBand₂ (ginibreBandedWithin_crossoverCenterAngularBandedPerturbation R)
    hEntry₁ hEntry₂ hEntry₃ hEntry₄
  let e₀ := ginibreRingAugmentedTensorEquiv l k
  let D₁ := D.submatrix e₀ e₀
  let D' := D₁.submatrix e e
  let E := crossoverCenterAngularEdgePerturbation (V-1)
  have hDE : D₁-A=E := crossoverLocalGaugedAugmented_center_flat_positive_sub V
  have hRaw : A+E=D₁ := by rw [← hDE]; abel
  have hD : A₀+B₀+Q₀+R₀ = D' :=
    calc
      _ = A₀+(B₀+Q₀+R₀) := by abel
      _ = A₀+crossoverCenterAngularBandedPerturbation (V-1) := congrArg (A₀+·) hP
      _ = (A+E).submatrix e e := rfl
      _ = D' := congrArg (fun T ↦ T.submatrix e e) hRaw
  have hDet₀ : A₀.det=A.det := Matrix.det_submatrix_equiv_self e A
  rw [hD,hDet₀] at hDet
  simp only [D',D₁] at hDet
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at hDet
  refine ⟨z,hDet,?_⟩
  have hTrace : (A₀⁻¹*(B₀+Q₀)).trace-((A₀⁻¹*B₀)*(A₀⁻¹*B₀)).trace/2 =
      (A⁻¹*B).trace+crossoverEdgeTraceLogCoefficient A B Q := by
    have hB : B₀=B.submatrix e e := rfl
    have hQ : Q₀=Q.submatrix e e := rfl
    rw [hB,hQ]
    unfold A₀
    have hSum : B.submatrix e e+Q.submatrix e e=(B+Q).submatrix e e := rfl
    rw [Matrix.inv_submatrix_equiv,hSum]
    simp only [Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv,
      crossoverEdgeTraceLogCoefficient,pow_two,Matrix.mul_add,Matrix.trace_add]
    ring
  rw [hTrace] at hErr
  exact hErr

end NHBandPoisson
