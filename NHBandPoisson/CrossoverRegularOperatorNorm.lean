module

public import NHBandPoisson.GinibreRingScalarDeterminantExpansion

/-! A uniform bound on the local regular-chart perturbation gives
an operator-norm bound independent of the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

theorem norm_sum_ginibreShiftedTensor_actual_sub_flat_le
    {l : ℕ} {F H A : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H] [Fintype A]
    (t : A → GinibreShiftedTensorTerm l F H)
    (hOffset : ∀ c, (t c).offset=0 ∨ (t c).offset=1 ∨ (t c).offset=-1)
    (r : Fin (l+1) → ℝ) {η : ℝ} (hη : 0≤η) (hη' : η≤1)
    (hr : ∀ i, 0≤r i) (hBound : ∀ i, r i≤η)
    (C D : A → ℝ)
    (hX : ∀ c i, GinibreAffineMatrixControl (r i) (C c)
      ((t c).left i) (t c).flatLeft ((t c).linearLeft i))
    (hY : ∀ c i, GinibreAffineMatrixControl (r i) (D c)
      ((t c).right i) (t c).flatRight ((t c).linearRight i)) :
    let S := ∑ c, ‖(t c).scalar‖*
      (2*(C c)*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*(D c)+4*(C c)*(D c))
    ‖(∑ c, (t c).actual)-(∑ c, (t c).flat)‖≤
      (3*(Fintype.card (Bool × (F × H)):ℝ)*S)*η := by
  intro S
  let E := (∑ c, (t c).actual)-(∑ c, (t c).flat)
  let e := ginibreSpatialSiteEdgeEquiv l (F × H)
  let b (c : A) := ‖(t c).scalar‖*
    (2*(C c)*‖(t c).flatRight‖+2*‖(t c).flatLeft‖*(D c)+4*(C c)*(D c))
  have hS : 0≤S := Finset.sum_nonneg fun c _ ↦ by
    have h₁ := (hX c 0).constant_nonneg
    have h₂ := (hY c 0).constant_nonneg
    change 0≤b c
    unfold b
    positivity
  have hE : E=∑ c, ((t c).actual-(t c).flat) := by simp only [E,Finset.sum_sub_distrib]
  have hBand : ginibreBandedWithin (fun i j ↦ cyclicBlockDistance i.1 j.1) 1 (E.submatrix e e) := by
    rintro ⟨i,s,x⟩ ⟨j,u,y⟩ hij
    have hNe (c : A) : j≠i+(t c).offset := by
      intro he
      exact (not_le_of_gt hij) (he ▸ cyclicBlockDistance_add_le_one (hOffset c) i)
    have hZ (c : A) (V : Fin (l+1) → Matrix (F × H) (F × H) ℂ) :
        (t c).embed V (e (i,s,x)) (e (j,u,y))=0 :=
      (t c).embed_apply_eq_zero_of_offset_ne V s u i j x y (hNe c)
    change E (e (i,s,x)) (e (j,u,y))=0
    rw [hE,Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro c _
    simp only [Matrix.sub_apply,GinibreShiftedTensorTerm.actual,GinibreShiftedTensorTerm.flat,hZ,sub_zero]
  have hEntry (i j : Fin (l+1) × (Bool × (F × H))) : ‖(E.submatrix e e) i j‖≤S*η := by
    rcases i with ⟨i,s,x⟩
    rcases j with ⟨j,u,y⟩
    change ‖E (e (i,s,x)) (e (j,u,y))‖≤_
    rw [hE,Matrix.sum_apply]
    have he (c : A) := (t c).norm_entry_deviation_and_remainder r hr
      (fun j ↦ (hBound j).trans hη') (hX c) (hY c) s u i j x y
    calc
      _ ≤ ∑ c, ‖((t c).actual-(t c).flat) (e (i,s,x)) (e (j,u,y))‖ := norm_sum_le _ _
      _ ≤ ∑ c, b c*r i := Finset.sum_le_sum fun c _ ↦ (he c).1
      _ = S*r i := by rw [Finset.sum_mul]
      _ ≤ S*η := mul_le_mul_of_nonneg_left (hBound i) hS
  change ‖E‖≤_
  rw [← ginibreL2OperatorNorm_submatrix_equiv E e]
  refine (l2_norm_ginibrePeriodicBand_le _ hBand (mul_nonneg hS hη) hEntry).trans_eq ?_
  norm_num
  ring

set_option maxHeartbeats 4200000 in
theorem exists_crossoverLocalGaugedAugmented_sup_error {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ (l : ℕ), 3≤l+1 → ∀ a : ℂ, ‖a‖^2≤1 →
      ∀ (g h R V : Fin (l+1) → Matrix (Fin k) (Fin k) ℂ)
      {η : ℝ}, 0≤η → η≤1/16 →
      let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
      (∀ i, ‖g i-1‖≤η ∧ ‖h i-1‖≤η ∧ ‖R i-Δ • 1‖≤η ∧ ‖V i-1‖≤η) →
      ‖crossoverLocalGaugedAugmented g h R V a-ginibreRingGaugedAugmentedFlat l k a‖≤C*η := by
  let D : ℝ := 1000000
  let W : ℝ := Fintype.card (Bool × (Fin k × Fin k))
  let S₀ := 9*(4*D+4*D^2)
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hW : 0<W := by unfold W; exact_mod_cast Fintype.card_pos
  refine ⟨3*W*S₀,by unfold S₀ D; positivity,?_⟩
  intro l hl a ha g h R V η hη hη' Δ hSize
  let A (i : Fin (l+1)) := ginibreSpecialActualBlocks (g i) (h i)
  let B (i : Fin (l+1)) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
  let R₁ (i : Fin (l+1)) := R i-Δ • 1
  let V₁ (i : Fin (l+1)) := V i-1
  let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
  let S := ∑ j, ‖(T j).scalar‖*(2*D*‖(T j).flatRight‖+2*‖(T j).flatLeft‖*D+4*D*D)
  have hD : 0≤D := by norm_num [D]
  have hD₁ : 1≤D := by norm_num [D]
  have hη₁ : η≤1 := hη'.trans (by norm_num)
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hΔ : ‖Δ‖≤1 := by
    unfold Δ
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith only [sq_nonneg ‖a‖]
  have hΔ' : ‖(1:ℂ)-(‖a‖:ℂ)^2‖≤1 := by
    simpa only [Δ,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one] using hΔ
  have hScalar (j : Fin 9) : ‖(T j).scalar‖≤1 ∧ ‖(T j).flatLeft‖≤1 ∧ ‖(T j).flatRight‖≤1 := by
    fin_cases j <;>
      simp [T,ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,Matrix.l2_opNorm_conjTranspose,
        norm_smul,norm_div,ha₁,hΔ] <;> norm_num <;> exact hΔ'
  have hControl (i : Fin (l+1)) (j : Fin 9) :
      GinibreAffineMatrixControl η D ((T j).left i) (T j).flatLeft ((T j).linearLeft i) ∧
        GinibreAffineMatrixControl η D ((T j).right i) (T j).flatRight ((T j).linearRight i) := by
    let n := finRotate (l+1) i
    obtain ⟨hLeft,hRight,h11,h12,h21,h22⟩ := ginibreLocalSpecialCoefficients_affine_blocks
      (g i) (h i) hη hη' (hSize i).1 (hSize i).2.1
    obtain ⟨hLeftN,hRightN,h11N,h12N,_,_⟩ := ginibreLocalSpecialCoefficients_affine_blocks
      (g n) (h n) hη hη' (hSize n).1 (hSize n).2.1
    have hOne := (GinibreAffineMatrixControl.const (1:Matrix (Fin k) (Fin k) ℂ) η).weaken hη hD
    have hRad : GinibreAffineMatrixControl η D (R i) (Δ • 1) (R₁ i) := by
      have he : Δ • 1+R₁ i=R i := by unfold R₁; abel
      rw [← he]
      exact (GinibreAffineMatrixControl.perturbation _ _ (hSize i).2.2.1).weaken hη hD₁
    have hPhase : GinibreAffineMatrixControl η D (V i) 1 (V₁ i) := by
      have he : (1:Matrix (Fin k) (Fin k) ℂ)+V₁ i=V i := by unfold V₁; abel
      rw [← he]
      exact (GinibreAffineMatrixControl.perturbation _ _ (hSize i).2.2.2).weaken hη hD₁
    fin_cases j <;>
      simp only [T,ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,Matrix.cons_val_succ,
        Matrix.cons_val_zero,ginibreSpecialActualBlocks] <;>
      apply And.intro <;>
      first
      | exact hOne
      | exact hRad
      | exact hPhase
      | exact hLeft
      | exact hRight
      | exact h11N
      | exact h12N
      | exact h21
      | exact h22
      | exact hLeftN.conjTranspose
      | exact hRight.conjTranspose
  have hS : S≤S₀ := by
    unfold S S₀
    calc
      _ ≤ ∑ _ : Fin 9, (4*D+4*D^2) := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨h₁,h₂,h₃⟩ := hScalar j
        calc
          _ ≤ 1*(2*D*1+2*1*D+4*D*D) := by unfold D; gcongr
          _ = _ := by ring
      _ = _ := by norm_num [nsmul_eq_mul]
  let e := ginibreRingAugmentedTensorEquiv l k
  have hActual := sum_actual_crossoverLocalScalarDeterminantTerms hl a g h R R₁ V V₁ B
  have hFlat := sum_flat_ginibreRingScalarDeterminantTerms hl a R R₁ V V₁ A B
  have hFlat' := ginibreRingGaugedAugmented_flat (l:=l) a (1:ComplexUnitary (Fin k))
  change (ginibreRingGaugedAugmentedFlat l k a).submatrix e e = _ at hFlat'
  rw [← ginibreL2OperatorNorm_submatrix_equiv _ e]
  change ‖(crossoverLocalGaugedAugmented g h R V a).submatrix e e-
    (ginibreRingGaugedAugmentedFlat l k a).submatrix e e‖≤_
  rw [← hActual,hFlat',← hFlat]
  refine (norm_sum_ginibreShiftedTensor_actual_sub_flat_le T
    (ginibreRingScalarDeterminantTerms_offset a R R₁ V V₁ A B)
    (fun _ ↦ η) hη hη₁ (fun _ ↦ hη) (fun _ ↦ le_rfl)
    (fun _ ↦ D) (fun _ ↦ D) (fun j i ↦ (hControl i j).1)
    (fun j i ↦ (hControl i j).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) hη

end NHBandPoisson
