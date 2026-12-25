module

public import NHBandPoisson.CrossoverRankOneRegularQuadraticTrace
public import NHBandPoisson.GinibreBandedGramInverse

/-! Uniform geometric decay of the flat inverse and of the lag
coefficients in the regular rank-one quadratic trace. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem exists_crossoverRankOneFlatInverse_entry_geometric {δ : ℝ} (hδ : 0<δ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧ ∀ (n : ℕ), 3≤n+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (s t : Bool) (i j : Fin (n+1)),
      ‖(ginibreFlatAugmentedSiteEdge (n+1) a)⁻¹ (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j)‖≤
        C*r^(cyclicBlockDistance i j) := by
  let K := 1+(2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let θ := 1-((3*K)^2)⁻¹
  let r := Real.sqrt θ
  have hK : 1≤K := le_add_of_nonneg_right (by positivity)
  have hK' : 0<K := zero_lt_one.trans_le hK
  have hN : 1<(3*K)^2 := by nlinarith only [hK,sq_nonneg (K-1)]
  have hθ₀ : 0<θ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN)
  have hθ₁ : θ<1 := sub_lt_self _ (inv_pos.mpr (by positivity))
  have hr₀ : 0<r := Real.sqrt_pos.mpr hθ₀
  have hr₁ : r<1 := (sq_lt_sq₀ hr₀.le zero_le_one).mp (by simpa [r,Real.sq_sqrt hθ₀.le] using hθ₁)
  refine ⟨(3*K^2)*θ⁻¹,r,by positivity,hr₀,hr₁,?_⟩
  intro n hn a ha s t i j
  let G := ginibreFlatAugmentedSiteEdge (n+1) a
  let e := crossoverRankOneSpatialEquiv n
  let A := G.submatrix e e
  let I := Fin (n+1) × Bool
  let d (i j : I) := cyclicBlockDistance i.1 j.1
  obtain ⟨hG,hGInv⟩ := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le n a hδ ha
  have ha' : ‖a‖≤1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [ha,hδ])
  have hA : IsUnit A.det := by
    change IsUnit (G.submatrix e e).det
    rwa [Matrix.det_submatrix_equiv_self]
  have hOp : ‖A‖≤3 := by
    change ‖G.submatrix e e‖≤3
    rw [ginibreL2OperatorNorm_submatrix_equiv]
    exact l2_norm_ginibreFlatAugmentedSiteEdge_le n a (by linarith only [ha,hδ])
  have hInv : ‖A⁻¹‖≤K := by
    change ‖(G.submatrix e e)⁻¹‖≤K
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv]
    exact hGInv.trans (by unfold K; linarith)
  have hBand : ginibreBandedWithin d 1 A := by
    change ginibreBandedWithin d 1 (G.submatrix e e)
    have hFlat : crossoverRankOneRegularCoefficientMatrix n
        (fun _ ↦ crossoverRankOneRegularCoefficients (a,0))=G :=
      crossoverRankOneRegularCoefficients_zero_eq_flat hn a ha'
    rw [← hFlat]
    exact crossoverRankOneRegularCoefficientMatrix_banded _
  have h := norm_entry_inv_ginibreBanded_decay (d:=d)
    (fun i ↦ cyclicBlockDistance_self i.1)
    (fun i j ↦ cyclicBlockDistance_comm i.1 j.1)
    (fun i j k ↦ cyclicBlockDistance_triangle i.1 j.1 k.1)
    (r:=1) (by norm_num) A hA hBand (by norm_num : (1:ℝ)≤3) hK hOp hInv (i,s) (j,t)
  let m := cyclicBlockDistance i j
  let k := (m-1)/2
  have hM : m≤2*k+2 := by
    have hdiv := Nat.mod_add_div (m-1) 2
    have hmod := Nat.mod_lt (m-1) (by norm_num : 0<2)
    unfold k
    omega
  have hPow : θ^k≤θ⁻¹*r^m := by
    have hR := pow_le_pow_of_le_one hr₀.le hr₁.le hM
    have hr₂ : r^2=θ := Real.sq_sqrt hθ₀.le
    rw [pow_add,pow_mul,hr₂,← pow_succ] at hR
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hθ₀).mpr (by simpa only [pow_succ] using hR)
  have hNorm : ‖G⁻¹ (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j)‖≤θ^k*(3*K^2) := by
    change ‖(G.submatrix e e)⁻¹ (i,s) (j,t)‖≤_ at h
    rw [Matrix.inv_submatrix_equiv,Matrix.submatrix_apply] at h
    exact h
  exact (hNorm.trans (mul_le_mul_of_nonneg_right hPow (by positivity))).trans_eq (by ring)

theorem exists_crossoverRankOneRegularTraceLagCoefficient_geometric {δ : ℝ} (hδ : 0<δ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧ ∀ (n : ℕ), 3≤n+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (c d : Fin 9) (j : Fin (n+1)),
      ‖crossoverRankOneRegularTraceLagCoefficient n a c d j‖≤C*r^(cyclicBlockDistance j 0) := by
  obtain ⟨C,r,hC,hr₀,hr₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  refine ⟨C^2*r⁻¹,r,by positivity,hr₀,hr₁,?_⟩
  intro n hn a ha c d j
  let u := crossoverRankOneRegularTermTemplate n c
  let v := crossoverRankOneRegularTermTemplate n d
  let G := ginibreFlatAugmentedSiteEdge (n+1) a
  have hd : v.offset=0 ∨ v.offset=1 ∨ v.offset=-1 :=
    ginibreRingScalarDeterminantTerms_offset 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ ginibreSpecialFlatBlocks 1) (fun _ ↦ ginibreSpecialFlatBlocks 1) d
  have hDist := (cyclicBlockDistance_triangle j (j+v.offset) 0).trans
    (Nat.add_le_add_right (cyclicBlockDistance_add_le_one hd j) _)
  have hPow : r^(cyclicBlockDistance (j+v.offset) 0)≤r⁻¹*r^(cyclicBlockDistance j 0) := by
    have h := pow_le_pow_of_le_one hr₀.le hr₁.le hDist
    rw [pow_add,pow_one] at h
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hr₀).mpr (by simpa only [mul_comm] using h)
  have hA := H n hn a ha u.colSite v.rowSite u.offset j
  have hB := H n hn a ha v.colSite u.rowSite (j+v.offset) 0
  have hA' := hA.trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hr₀.le hr₁.le))
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hPow hC.le)
  unfold crossoverRankOneRegularTraceLagCoefficient
  rw [norm_mul]
  exact (mul_le_mul hA' hB' (norm_nonneg _) hC.le).trans_eq (by ring)

end NHBandPoisson
