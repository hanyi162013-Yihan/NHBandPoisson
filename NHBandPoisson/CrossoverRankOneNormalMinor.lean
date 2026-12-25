module

public import NHBandPoisson.GinibreFlatJacobiBorder
public import NHBandPoisson.GinibreDeterminantUniformDifference
public import NHBandPoisson.GinibreBandedInverse

/-! The two gauged normal columns in Section 16 produce the weighted
phase averages. Their compressed inverse is stable if the columns
are approximately invariant under the flat action. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "U" => Unit ⊕ Unit
local notation "N" => Matrix S U ℂ
local notation "V" => Matrix J Unit ℂ
local notation "A" => Matrix S S ℂ
local notation "B" => Matrix U U ℂ

def crossoverPairedNormalColumns (v e : J → ℂ) : N :=
  Matrix.fromBlocks (Matrix.of (fun i _ ↦ v i) : V) 0 0 (Matrix.of (fun i _ ↦ e i) : V)

def crossoverRankOneNormalEigenvalues (a : ℂ) : B :=
  Matrix.fromBlocks (((1-‖a‖^2:ℝ):ℂ) • (1:Matrix Unit Unit ℂ)) 0 0
    ((2/3:ℂ) • (1:Matrix Unit Unit ℂ))

def crossoverRankOneNormalReciprocal (a : ℂ) : B :=
  Matrix.fromBlocks ((((1-‖a‖^2:ℝ):ℂ)⁻¹) • (1:Matrix Unit Unit ℂ)) 0 0
    ((3/2:ℂ) • (1:Matrix Unit Unit ℂ))

theorem crossoverRankOneNormalEigenvalues_mul_reciprocal (a : ℂ) (ha : ‖a‖^2<1) :
    crossoverRankOneNormalEigenvalues a*crossoverRankOneNormalReciprocal a=1 := by
  have hr : (1-(‖a‖:ℂ)^2)≠0 := by exact_mod_cast (sub_pos.mpr ha).ne'
  simp only [crossoverRankOneNormalEigenvalues,crossoverRankOneNormalReciprocal,
    Matrix.fromBlocks_multiply,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_zero,
    zero_add,add_zero,smul_smul]
  norm_num [inv_mul_cancel₀ hr,Matrix.fromBlocks_one]

theorem det_crossoverRankOneNormalOverlap (a : ℂ) (v e : J → ℝ) (u : J → ℂ) :
    let L := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (e i:ℂ))
    let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*e i)
    (Lᴴ*R*crossoverRankOneNormalReciprocal a).det=
      (((1-‖a‖^2:ℝ):ℂ)⁻¹*(3/2:ℂ))*(∑ i, (v i:ℂ)^2*star (u i))*(∑ i, (e i:ℂ)^2*u i) := by
  intro L R
  unfold L R crossoverPairedNormalColumns crossoverRankOneNormalReciprocal
  simp only [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,Matrix.mul_one,smul_zero,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Fintype.card_unit,pow_one]
  rw [Matrix.det_eq_elem_of_subsingleton _ (),Matrix.det_eq_elem_of_subsingleton _ ()]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,star_mul,Complex.star_def,Complex.conj_ofReal]
  rw [show (∑ i : J, (v i:ℂ)*((starRingEnd ℂ) (u i))*(v i:ℂ)) = ∑ i, (v i:ℂ)^2*(starRingEnd ℂ) (u i) by
    apply Finset.sum_congr rfl; intro i _; ring,
    show (∑ i : J, (e i:ℂ)*(u i*(e i:ℂ))) = ∑ i, (e i:ℂ)^2*u i by
      apply Finset.sum_congr rfl; intro i _; ring]
  ring

theorem crossoverRankOneNormalOverlap_withJacobian (a : ℂ) (ha : ‖a‖^2<1)
    (F : J → ℝ) (hF : ∀ i, 0<F i) (u : J → ℂ) :
    let n := (l+1:ℝ)
    let invSum := ∑ i, (F i)⁻¹
    let v i := Real.sqrt (F i/n)
    let e i := Real.sqrt ((F i)⁻¹/invSum)
    let L := crossoverPairedNormalColumns (fun i ↦ u i*v i) (fun i ↦ (e i:ℂ))
    let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*e i)
    ((invSum/n:ℝ):ℂ)*(Lᴴ*R*crossoverRankOneNormalReciprocal a).det/
      (((1-‖a‖^2:ℝ):ℂ)⁻¹*(3/2:ℂ))=
      ((∑ i, (F i:ℂ)*star (u i))/(n:ℂ))*((∑ i, ((F i:ℂ)⁻¹)*u i)/(n:ℂ)) := by
  intro n invSum v e L R
  have hn : 0<n := by unfold n; positivity
  have hS : 0 < invSum := Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hF i)) Finset.univ_nonempty
  have hn' : (n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hS' : (invSum:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have ha' : ((1-‖a‖^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'
  have hV (i : J) : (v i:ℂ)^2=(F i:ℂ)/(n:ℂ) := by
    unfold v
    rw [← Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (hF i).le hn.le),Complex.ofReal_div]
  have hE (i : J) : (e i:ℂ)^2=((F i:ℂ)⁻¹)/(invSum:ℂ) := by
    unfold e
    rw [← Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (inv_nonneg.mpr (hF i).le) hS.le),
      Complex.ofReal_div,Complex.ofReal_inv]
  have h := det_crossoverRankOneNormalOverlap a v e u
  change (Lᴴ*R*crossoverRankOneNormalReciprocal a).det=_ at h
  simp_rw [hV,hE,div_mul_eq_mul_div,← Finset.sum_div] at h
  rw [h,Complex.ofReal_div]
  field_simp [hn',hS',ha']

theorem crossoverRankOneFlatNormal_residual (a : ℂ) (v e : J → ℂ) :
    let vCol : V := Matrix.of (fun i _ ↦ v i)
    let eCol : V := Matrix.of (fun i _ ↦ e i)
    let R := crossoverPairedNormalColumns v e
    let P := ginibreForwardShiftComplex (l+1)
    ginibreFlatAugmentedSiteEdge (l+1) a*R-R*crossoverRankOneNormalEigenvalues a=
      Matrix.fromBlocks (0:V) ((a/3) • (P.transpose*eCol-eCol))
        ((-star a/3) • (P*vCol-vCol)) ((1/9:ℂ) • ((P*eCol-eCol)+(P.transpose*eCol-eCol))) := by
  intro v₀ e₀ R P
  have hAdj : P.transposeᴴ=P := by
    simp only [P,ginibreForwardShiftComplex,Matrix.transpose_permMatrix,Matrix.conjTranspose_permMatrix,
      inv_inv]
  have hΘ : ginibreFlatEdgeTheta (l+1)=(1/3:ℂ) • (P.transpose-1) := by
    change ((1/3:ℝ):ℂ) • (P.transpose-1)=(1/3:ℂ) • (P.transpose-1)
    norm_num [Complex.ofReal_div]
  have hΘ' : (ginibreFlatEdgeTheta (l+1))ᴴ=(1/3:ℂ) • (P-1) := by
    rw [hΘ,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hAdj,
      show star (1/3:ℂ)=1/3 by
        rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num [Complex.ofReal_div],
          Complex.star_def,Complex.conj_ofReal]]
  have hK : ginibreFlatEdgeKernel (l+1)*e₀-(2/3:ℂ) • e₀=
      (1/9:ℂ) • ((P*e₀-e₀)+(P.transpose*e₀-e₀)) := by
    change (((1/3:ℝ):ℂ) • (1+(1/3:ℂ) • (1+P+P.transpose)))*e₀-(2/3:ℂ) • e₀=_
    push_cast
    simp only [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  change ginibreFlatAugmentedSiteEdge (l+1) a*(Matrix.fromBlocks v₀ 0 0 e₀)-
    (Matrix.fromBlocks v₀ 0 0 e₀)*crossoverRankOneNormalEigenvalues a=_
  simp only [ginibreFlatAugmentedSiteEdge,crossoverRankOneNormalEigenvalues,Matrix.fromBlocks_multiply,
    Matrix.mul_zero,zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul]
  ext (i|i) (j|j)
  · simp
  · simp only [Matrix.sub_apply,Matrix.fromBlocks_apply₁₂,hΘ,Matrix.smul_mul,Matrix.sub_mul,
      Matrix.one_mul,smul_smul,smul_zero,Matrix.zero_apply,sub_zero,div_eq_mul_inv,one_mul]
  · simp only [Matrix.sub_apply,Matrix.fromBlocks_apply₂₁,hΘ',Matrix.smul_mul,Matrix.sub_mul,
      Matrix.one_mul,smul_smul,smul_zero,Matrix.zero_apply,sub_zero,div_eq_mul_inv,one_mul]
  · exact congrArg (fun W : V ↦ W i j) hK

set_option maxHeartbeats 3600000 in
theorem norm_det_crossoverRankOneNormalMinor_error_le
    (a : ℂ) (ha : ‖a‖^2<1) (D : A) (hD : IsUnit D.det) (L R : N)
    (hL : ‖L‖≤1) (hR : ‖R‖≤1) {K : ℝ} (hK : 1≤K)
    (hDinv : ‖D⁻¹‖≤K) (hE : ‖crossoverRankOneNormalReciprocal a‖≤K) :
    let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
    let E₀ := crossoverRankOneNormalEigenvalues a
    let E := crossoverRankOneNormalReciprocal a
    ‖(Lᴴ*D⁻¹*R).det-(Lᴴ*R*E).det‖≤
      4*K^4*(‖D-D₀‖+‖D₀*R-R*E₀‖) := by
  intro D₀ E₀ E
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hEE : E₀*E=1 := crossoverRankOneNormalEigenvalues_mul_reciprocal a ha
  have hDI := Matrix.nonsing_inv_mul D hD
  have hLH : ‖Lᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  let P : B := Lᴴ*D⁻¹*R
  let Q : B := Lᴴ*R*E
  have hLD : ‖Lᴴ*D⁻¹‖≤K := by
    refine (Matrix.l2_opNorm_mul Lᴴ D⁻¹).trans ?_
    exact (mul_le_mul hLH hDinv (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hLR : ‖Lᴴ*R‖≤1 := by
    refine (Matrix.l2_opNorm_mul Lᴴ R).trans ?_
    exact (mul_le_mul hLH hR (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hP : ‖P‖≤K := by
    refine (Matrix.l2_opNorm_mul (Lᴴ*D⁻¹) R).trans ?_
    exact (mul_le_mul hLD hR (norm_nonneg _) hK₀).trans_eq (mul_one _)
  have hQ : ‖Q‖≤K := by
    refine (Matrix.l2_opNorm_mul (Lᴴ*R) E).trans ?_
    exact (mul_le_mul hLR hE (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let v := ‖D-D₀‖+‖D₀*R-R*E₀‖
  have hv : 0≤v := by unfold v; positivity
  have hA : ‖D*R-R*E₀‖≤v := by
    have hEq : (D-D₀)*R+(D₀*R-R*E₀)=D*R-R*E₀ := by rw [Matrix.sub_mul,sub_add_sub_cancel]
    rw [← hEq]
    have h : ‖(D-D₀)*R‖≤‖D-D₀‖ := (Matrix.l2_opNorm_mul (D-D₀) R).trans
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans_eq (mul_one _))
    exact (norm_add_le _ _).trans (add_le_add h le_rfl)
  have hId : P-Q= -(Lᴴ*D⁻¹*(D*R-R*E₀)*E) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,neg_sub]
    unfold P Q
    have h₁ : Lᴴ*D⁻¹*(D*R)*E=Lᴴ*R*E := calc
      _ = Lᴴ*(D⁻¹*D)*R*E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDI,Matrix.mul_one]
    have h₂ : Lᴴ*D⁻¹*(R*E₀)*E=Lᴴ*D⁻¹*R := calc
      _ = Lᴴ*D⁻¹*R*(E₀*E) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEE,Matrix.mul_one]
    rw [h₁,h₂]
  have hDiff : ‖P-Q‖≤K^2*v := by
    rw [hId,norm_neg]
    have hX := (Matrix.l2_opNorm_mul (Lᴴ*D⁻¹) (D*R-R*E₀)).trans
      (mul_le_mul hLD hA (norm_nonneg _) hK₀)
    refine (Matrix.l2_opNorm_mul (Lᴴ*D⁻¹*(D*R-R*E₀)) E).trans ?_
    exact (mul_le_mul hX hE (norm_nonneg _) (mul_nonneg hK₀ hv)).trans_eq (by ring)
  have h := norm_det_sub_det_le_of_entries P Q K (K^2*v) hK (by positivity)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm _ i j).trans hP)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm _ i j).trans hQ)
    (fun i j ↦ (norm_entry_le_ginibreL2OperatorNorm (P-Q) i j).trans hDiff)
  refine h.trans_eq ?_
  norm_num [Fintype.card_sum]
  ring

end NHBandPoisson
