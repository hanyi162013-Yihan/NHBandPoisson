module

public import NHBandPoisson.CrossoverCyclicJacobianFeedback
public import NHBandPoisson.GinibreAngularLocalJacobianBounds
public import NHBandPoisson.GinibreIncrementLinearError

/-! On a uniform small compact chart, each normalized off-diagonal
derivative block is a contraction. The cyclic correction is exponentially small. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem norm_inverse_mul_of_scaled_identity_near {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (A B : Matrix I I ℝ)
    {a b ρ ε : ℝ} (hb : 1/2≤b) (hρ₀ : 0≤ρ) (hρ₁ : ρ<1) (hRat : |a/b|≤ρ)
    (hε : ε≤(1-ρ)/16) (hA : ‖A-b • 1‖≤ε) (hB : ‖B-a • 1‖≤ε) :
    IsUnit A.det ∧ ‖A⁻¹*B‖≤(1+ρ)/2 := by
  let M := Matrix I I ℝ
  let E := A-b • (1:M)
  let G := b⁻¹ • E
  let c := a/b
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hε₀ : 0≤ε := (norm_nonneg E).trans hA
  have hε₁ : ε≤1/4 := by linarith only [hε,hρ₀]
  have hbInv : b⁻¹≤2 := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hb
  have hG : ‖G‖<1 := by
    have h : ‖G‖≤2*ε := by
      dsimp only [G]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb₀.le)]
      exact mul_le_mul hbInv hA (norm_nonneg _) (by norm_num)
    linarith only [h,hε₁]
  have hU : IsUnit ((1:M)+G) := by
    have hn : ‖-G‖<1 := by rw [norm_neg]; exact hG
    simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hn
  have hEq : A=b • ((1:M)+G) := by
    dsimp only [G,E]
    rw [smul_add,smul_smul,mul_inv_cancel₀ hb₀.ne',one_smul,add_sub_cancel]
  have hUnit : IsUnit A.det := by
    rw [hEq,Matrix.det_smul]
    exact (IsUnit.pow _ hb₀.ne'.isUnit).mul ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hBA : b • A⁻¹=(1:M)-E*A⁻¹ := by
    have hCalc : (b • (1:M)+E)*A⁻¹=1 := by
      have he : b • (1:M)+E=A := by dsimp only [E]; abel
      rw [he,Matrix.mul_nonsing_inv A hUnit]
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] at hCalc
    exact eq_sub_of_add_eq hCalc
  have hInv : ‖A⁻¹‖≤4 := by
    have h : b*‖A⁻¹‖≤1+ε*‖A⁻¹‖ := by
      calc
        _ = ‖b • A⁻¹‖ := by rw [norm_smul,Real.norm_of_nonneg hb₀.le]
        _ ≤ ‖(1:M)‖+‖E*A⁻¹‖ := by rw [hBA]; exact norm_sub_le _ _
        _ ≤ _ := by rw [norm_one]; exact add_le_add le_rfl ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    have hBon := mul_le_mul_of_nonneg_right hb (norm_nonneg (A⁻¹))
    have hEon := mul_le_mul_of_nonneg_right hε₁ (norm_nonneg (A⁻¹))
    linarith only [h,hBon,hEon]
  have hc : |c|≤ρ := hRat
  have hDiff : ‖B-c • A‖≤(1+ρ)*ε := by
    have hRep : B-c • A=(B-a • (1:M))-c • E := by
      have hScale : c*b=a := div_mul_cancel₀ a hb₀.ne'
      dsimp only [E]
      rw [smul_sub,smul_smul,hScale]
      abel
    rw [hRep]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add hB (mul_le_mul hc hA (norm_nonneg _) hρ₀)).trans_eq (by ring)
  have hAB : A⁻¹*B=c • (1:M)+A⁻¹*(B-c • A) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.nonsing_inv_mul A hUnit]
    abel
  refine ⟨hUnit,?_⟩
  calc
    _ ≤ ‖c • (1:M)‖+‖A⁻¹*(B-c • A)‖ := by rw [hAB]; exact norm_add_le _ _
    _ ≤ ρ+4*((1+ρ)*ε) := by
      rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
      exact add_le_add hc ((norm_mul_le _ _).trans (mul_le_mul hInv hDiff (norm_nonneg _) (by norm_num)))
    _ ≤ ρ+8*ε := by
      have h := mul_le_mul_of_nonneg_right hρ₁.le hε₀
      linarith only [h]
    _ ≤ _ := by linarith only [hε]

theorem exists_norm_ginibreAngularLocalNormalizedBlock_le {k : ℕ} (hk : 0<k)
    {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ ρ δ : ℝ,0<ρ ∧ ρ<1 ∧ 0<δ ∧ ∀ q∈Icc (0:ℝ) qMax,
      ∀ X Y : Matrix (Fin k) (Fin k) ℂ,ginibreMatrixOperatorNorm X+ginibreMatrixOperatorNorm Y≤δ →
      let a := ginibreAngularIncrementWeight q
      let b := 1-a
      let A := ginibreAngularLocalRightBlock a b X Y
      let B := ginibreAngularLocalLeftBlock a b X Y
      IsUnit A.det ∧ ‖A⁻¹*B‖≤ρ := by
  let I := Fin k × Fin k
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let M := Matrix I I ℝ
  obtain ⟨r,⟨hr₀,hr₁⟩,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  obtain ⟨D,hD,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  obtain ⟨K,s,hK,hs,hLocal⟩ := exists_ginibreAngularLocalJacobianBlocks_bound (k:=k) hk hD
  let ε := (1-r)/16
  let C := (Fintype.card I:ℝ)*(2*K)
  have hC : 0<C := by
    have hI : 0<(Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos hI (by positivity)
  let δ := min s (min 1 (ε/C))
  refine ⟨(1+r)/2,δ,by linarith only [hr₀],by linarith only [hr₁],
    lt_min hs (lt_min zero_lt_one (div_pos (by unfold ε; linarith only [hr₁]) hC)),?_⟩
  intro q hq X Y hXY a b A B
  let w := ginibreMatrixOperatorNorm X+ginibreMatrixOperatorNorm Y
  have hw₀ : 0≤w := by
    dsimp only [w]
    rw [ginibreMatrixOperatorNorm_eq,ginibreMatrixOperatorNorm_eq]
    positivity
  have hw₁ : w≤1 := hXY.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw₂ : w^2≤w := by rw [pow_two]; exact mul_le_of_le_one_right hw₀ hw₁
  have hW : C*w≤ε := by
    simpa only [mul_comm] using (le_div_iff₀ hC).mp (hXY.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ha,hb⟩ := hWeight q hq
  have hBlocks (i j : I) : |(A-b • (1:M)) i j|≤(2*K)*w ∧ |(B-a • (1:M)) i j|≤(2*K)*w := by
    obtain ⟨hL,hR,hLR,hRR⟩ := hLocal a b ha hb X Y (hXY.trans (min_le_left _ _)) i j
    have heR : (A-b • (1:M)) i j=ginibreAngularLocalRightCommutator a b X i j+
        ginibreAngularLocalRightRemainder a b X Y i j := by
      let R := ginibreAngularLocalRightCommutator a b X
      exact congrArg (fun E : M ↦ E i j) (show A-b • (1:M)=R+(A-b • 1-R) by abel)
    have heL : (B-a • (1:M)) i j=ginibreAngularLocalLeftCommutator a b Y i j+
        ginibreAngularLocalLeftRemainder a b X Y i j := by
      let L := ginibreAngularLocalLeftCommutator a b Y
      exact congrArg (fun E : M ↦ E i j) (show B-a • (1:M)=L+(B-a • 1-L) by abel)
    rw [heR,heL]
    change |ginibreAngularLocalLeftCommutator a b Y i j|≤K*w at hL
    change |ginibreAngularLocalRightCommutator a b X i j|≤K*w at hR
    have h₂ := mul_le_mul_of_nonneg_left hw₂ hK.le
    exact ⟨(abs_add_le _ _).trans ((add_le_add hR (hRR.trans h₂)).trans_eq (by ring)),
      (abs_add_le _ _).trans ((add_le_add hL (hLR.trans h₂)).trans_eq (by ring))⟩
  have hNorm (E : M) (hE : ∀ i j,|E i j|≤(2*K)*w) : ‖E‖≤ε := by
    have h : ‖E‖≤C*w := by
      apply l2_norm_le_ginibreSchurTest _ (mul_nonneg hC.le hw₀)
      · intro i
        exact (Finset.sum_le_sum fun j _ ↦ hE i j).trans_eq (by simp [C,nsmul_eq_mul,mul_assoc])
      · intro j
        exact (Finset.sum_le_sum fun i _ ↦ hE i j).trans_eq (by simp [C,nsmul_eq_mul,mul_assoc])
    exact h.trans hW
  apply norm_inverse_mul_of_scaled_identity_near A B
    (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1 hr₀ hr₁
    (by simpa only [neg_div,abs_neg] using hRatio q hq) (le_rfl : ε≤(1-r)/16)
  · exact hNorm _ (fun i j ↦ (hBlocks i j).1)
  · exact hNorm _ (fun i j ↦ (hBlocks i j).2)

end NHBandPoisson
