module

public import NHBandPoisson.CrossoverRankOneQuadraticReferenceLimit

/-! A common angular shift changes the quadratic trace only by the
pure constant-increment trace, because the pinned fields sum to zero. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Fin.IntCast Fin.NatCast Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem crossoverRankOneIncrementProductSum_add_const (b y : J → ℝ)
    (hb : (∑ i, b i)=0) (hy : (∑ i, y i)=0) (u v : ℝ) (d : J) (r s : Fin 5) :
    crossoverRankOneIncrementProductSum (fun i ↦ b i+u) (fun i ↦ y i+v) d r s =
      crossoverRankOneIncrementProductSum b y d r s+
        crossoverRankOneIncrementProductSum (fun _ ↦ u) (fun _ ↦ v) d r s := by
  simp only [crossoverRankOneIncrementProductSum_eq_shift]
  let p := crossoverRankOneIncrementField r
  let q := crossoverRankOneIncrementField s
  let U := if p then u else v
  let V := if q then u else v
  let X := crossoverRankOneIncrementSelect b y p
  let Y := crossoverRankOneIncrementSelect b y q
  let e := Equiv.addRight (d+Int.cast (crossoverRankOneIncrementOffset s-crossoverRankOneIncrementOffset r))
  have hSel (t : Bool) (i : J) :
      crossoverRankOneIncrementSelect (fun i ↦ b i+u) (fun i ↦ y i+v) t i =
        crossoverRankOneIncrementSelect b y t i+(if t then u else v) := by cases t <;> rfl
  have hConst (t : Bool) (i : J) :
      crossoverRankOneIncrementSelect (fun _ ↦ u) (fun _ ↦ v) t i=(if t then u else v) := by cases t <;> rfl
  simp only [hSel,hConst]
  change (∑ i, (X i+U)*(Y (e i)+V))=(∑ i, X i*Y (e i))+(∑ _ : J, U*V)
  have hX : (∑ i, X i)=0 := by unfold X crossoverRankOneIncrementSelect; split_ifs <;> assumption
  have hY : (∑ i, Y (e i))=0 := (Equiv.sum_comp e Y).trans (by
    unfold Y crossoverRankOneIncrementSelect
    split_ifs <;> assumption)
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hX,hY,zero_mul,
    mul_zero,add_zero,zero_add]

theorem crossoverRankOneRegularQuadraticTrace_add_const (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (b y : J → ℝ)
    (hb : (∑ i, b i)=0) (hy : (∑ i, y i)=0) (u v : ℝ) :
    crossoverRankOneRegularQuadraticTrace a (fun i ↦ b i+u) (fun i ↦ y i+v) =
      crossoverRankOneRegularQuadraticTrace a b y+
        crossoverRankOneRegularQuadraticTrace (l:=l) a (fun _ ↦ u) (fun _ ↦ v) := by
  simp only [crossoverRankOneRegularQuadraticTrace,
    trace_crossoverRankOneRegularQuadraticMatrix_eq_monomials a hG,
    trace_crossoverRankOneRegularLinearMatrix_square_eq_monomials a hG,
    crossoverRankOneIncrementProductSum_add_const b y hb hy u v,Complex.ofReal_add,
    mul_add,Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 1300000 in
theorem exists_norm_crossoverRankOneRegularQuadraticTrace_le {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) (a : ℂ), δ≤1-‖a‖^2 → ∀ (b y : Fin (n+1) → ℝ),
      ‖crossoverRankOneRegularQuadraticTrace a b y‖≤
        C*(∑ i, ‖crossoverRankOneLocalIncrement b y i‖^2) := by
  obtain ⟨C,hC,H⟩ := exists_crossoverRankOneRegularTaylorCoefficients_norm_le
  let K := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  have hK : 0≤K := by unfold K; positivity
  have hC₀ : 0≤C := zero_le_one.trans hC
  refine ⟨108*K*C+486*K^2*C^2,by positivity,?_⟩
  intro n a ha b y
  let G := ginibreFlatAugmentedSiteEdge (n+1) a
  let B := crossoverRankOneRegularLinearMatrix a b y
  let Q := crossoverRankOneRegularQuadraticMatrix a b y
  let v (i : Fin (n+1)) := crossoverRankOneLocalIncrement b y i
  let S := ∑ i, ‖v i‖^2
  let e := crossoverRankOneSpatialEquiv n
  let b₁ := B.submatrix e e
  let q₁ := Q.submatrix e e
  have hA : ‖a‖≤1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [ha,hδ])
  have hN : ‖G⁻¹‖≤K := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le n a hδ ha).2
  have hBb := crossoverRankOneRegularCoefficientMatrix_banded (l:=n)
    (fun i ↦ crossoverRankOneRegularLinearCoefficients a (v i))
  have hQb := crossoverRankOneRegularCoefficientMatrix_banded (l:=n)
    (fun i ↦ crossoverRankOneRegularQuadraticCoefficients a (v i))
  have hB (i j : Fin (n+1) × Bool) : ‖b₁ i j‖≤9*C*‖v i.1‖ := by
    have h := norm_crossoverRankOneRegularCoefficientMatrix_entry_le (l:=n)
      (fun i ↦ crossoverRankOneRegularLinearCoefficients a (v i)) i j
    exact (h.trans (mul_le_mul_of_nonneg_left (H a (v i.1) hA).1 (by norm_num))).trans_eq (by ring)
  have hQ (i j : Fin (n+1) × Bool) : ‖q₁ i j‖≤9*C*‖v i.1‖^2 := by
    have h := norm_crossoverRankOneRegularCoefficientMatrix_entry_le (l:=n)
      (fun i ↦ crossoverRankOneRegularQuadraticCoefficients a (v i)) i j
    exact (h.trans (mul_le_mul_of_nonneg_left (H a (v i.1) hA).2 (by norm_num))).trans_eq (by ring)
  have hQL : (∑ j, ∑ i, ‖q₁ i j‖)≤108*C*S := by
    have h := sum_norm_ginibrePeriodicBand_le q₁ 1 hQb (fun i ↦ 9*C*‖v i‖^2)
      (fun _ ↦ by positivity) hQ
    simp only [Nat.cast_one,Fintype.card_bool,Nat.cast_ofNat,← Finset.mul_sum] at h
    exact h.trans_eq (by dsimp only [S]; ring)
  have hBF : ginibreComplexFrobeniusSq B≤972*C^2*S := by
    have h := ginibreComplexFrobeniusSq_periodicBand_le b₁ 1 hBb (fun i ↦ 9*C*‖v i‖) hB
    simp only [ginibreComplexFrobeniusSq_submatrix_equiv,b₁,Nat.cast_one,Fintype.card_bool,Nat.cast_ofNat,
      mul_pow,← Finset.mul_sum] at h
    exact h.trans_eq (by dsimp only [S]; ring)
  have hT₁ : ‖(G⁻¹*Q).trace‖≤K*(108*C*S) := by
    have h := norm_trace_mul_le_ginibreEntrySum (G⁻¹.submatrix e e) q₁
    have he : ((G⁻¹.submatrix e e)*q₁).trace=(G⁻¹*Q).trace := by
      simp only [q₁,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
    rw [he,ginibreL2OperatorNorm_submatrix_equiv] at h
    exact h.trans (mul_le_mul hN hQL (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK)
  have hT₂ : ‖((G⁻¹*B)*(G⁻¹*B)).trace‖≤K^2*(972*C^2*S) := by
    have h := norm_trace_crossoverRegularProduct_le (G⁻¹*B) (G⁻¹*B)
    rw [← pow_two (Real.sqrt (ginibreComplexFrobeniusSq (G⁻¹*B))),
      Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)] at h
    refine h.trans ((ginibreComplexFrobeniusSq_mul_le G⁻¹ B).trans ?_)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hN 2) hBF
      (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _)
  change ‖(G⁻¹*Q).trace-((G⁻¹*B)*(G⁻¹*B)).trace/2‖≤_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  exact (add_le_add hT₁ (div_le_div_of_nonneg_right hT₂ (by norm_num))).trans_eq (by ring)

end NHBandPoisson
