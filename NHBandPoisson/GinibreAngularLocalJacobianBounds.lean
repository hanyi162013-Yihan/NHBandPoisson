module

public import NHBandPoisson.GinibreAngularLocalJacobianBlocks

/-! Uniform first- and second-order bounds for the local angular Jacobian blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem norm_ginibreAngularBCHCommutator_le_mul (X Y : M) :
    ‖ginibreAngularBCHCommutator X Y‖ ≤ ‖X‖*‖Y‖ := by
  rw [ginibreAngularBCHCommutator_eq_scaled,norm_smul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),Complex.norm_I,one_mul]
  have h := (norm_sub_le (X*Y) (Y*X)).trans (add_le_add (norm_mul_le X Y) (norm_mul_le Y X))
  linarith only [h,mul_comm ‖Y‖ ‖X‖]

open scoped Matrix.Norms.Elementwise in
private theorem abs_ginibreComplexHermitianReadout_entry_le (T : M) (i : I) :
    |(ginibreComplexHermitianReadout T i).re| ≤ ginibreMatrixOperatorNorm T :=
  (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm (ginibreComplexHermitianReadout T) i).trans
    ((norm_ginibreComplexHermitianReadout_le T).trans (norm_le_ginibreMatrixOperatorNorm T)))

theorem exists_ginibreAngularLocalJacobianBlocks_bound (hk : 0<k) {B : ℝ} (hB : 1≤B) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ β₀ β₁ : ℝ, |β₀|≤B → |β₁|≤B →
      ∀ X Y : M, ‖X‖+‖Y‖≤δ → ∀ i j : I,
        |ginibreAngularLocalLeftCommutator β₀ β₁ Y i j|≤C*(‖X‖+‖Y‖) ∧
        |ginibreAngularLocalRightCommutator β₀ β₁ X i j|≤C*(‖X‖+‖Y‖) ∧
        |ginibreAngularLocalLeftRemainder β₀ β₁ X Y i j|≤C*(‖X‖+‖Y‖)^2 ∧
        |ginibreAngularLocalRightRemainder β₀ β₁ X Y i j|≤C*(‖X‖+‖Y‖)^2 := by
  obtain ⟨A,d,hA,hd,hLoc⟩ := exists_norm_ginibreHermitianLogProduct_fderiv_sub_BCH_le_closed (k:=k) hk
  let f := ∑ j : I, ‖ginibreHermitianCoordinateMap k (Pi.single j 1)‖
  let C := (1+f)*(B^2+A*B^3)
  have hB₀ : 0<B := by linarith
  have hf : 0≤f := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC : 0<C := by dsimp only [C]; positivity
  have hC₁ : f*B^2≤C := by
    unfold C
    nlinarith [mul_nonneg hf (mul_nonneg hA.le (pow_nonneg hB₀.le 3)),
      sq_nonneg B,mul_nonneg hA.le (pow_nonneg hB₀.le 3)]
  have hC₂ : f*(A*B^3)≤C := by
    unfold C
    nlinarith [mul_nonneg hf (sq_nonneg B),sq_nonneg B,mul_nonneg hA.le (pow_nonneg hB₀.le 3)]
  refine ⟨C,d/B,hC,div_pos hd hB₀,fun β₀ β₁ hb₀ hb₁ X Y hXY i j ↦ ?_⟩
  let w := ‖X‖+‖Y‖
  let Q := ginibreHermitianCoordinateMap k (Pi.single j 1)
  let K₀ := β₀ • Q
  let K₁ := β₁ • Q
  let rd := ginibreHermitianCoordinateReadout k
  have hw : 0≤w := by dsimp [w]; positivity
  have hr : B*w≤d := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₀).mp hXY
  have hQ : ‖Q‖≤f := Finset.single_le_sum (fun i _ ↦ norm_nonneg
    (ginibreHermitianCoordinateMap k (Pi.single i 1))) (Finset.mem_univ j)
  have hSX : ‖β₀ • X‖≤B*w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb₀ (le_add_of_nonneg_right (norm_nonneg Y)) (norm_nonneg _) hB₀.le
  have hSY : ‖β₁ • Y‖≤B*w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb₁ (le_add_of_nonneg_left (norm_nonneg X)) (norm_nonneg _) hB₀.le
  have hK (β : ℝ) (hb : |β|≤B) : ‖β • Q‖≤B*f := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hb hQ (norm_nonneg _) hB₀.le
  have hRd (T : M) : |rd T i|≤‖T‖ := by
    change |ginibreHermitianCoordinateReadout k T i|≤_
    rw [ginibreHermitianCoordinateReadout_apply]
    exact abs_ginibreComplexHermitianReadout_entry_le T i
  have hCrd (β : ℝ) (hb : |β|≤B) (Z : M) (hz : ‖Z‖≤B*w) :
      |β*(rd (ginibreAngularBCHCommutator Z Q)) i|≤C*w := by
    rw [abs_mul]
    calc
      _ ≤ B*((B*w)*f) := by
        refine mul_le_mul hb ((hRd _).trans ?_) (abs_nonneg _) hB₀.le
        exact (norm_ginibreAngularBCHCommutator_le_mul Z Q).trans
          (mul_le_mul hz hQ (norm_nonneg _) (mul_nonneg hB₀.le hw))
      _ = (f*B^2)*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hw
  have hZeroL (Z : M) : ginibreAngularBCHCommutator 0 Z=0 := by simp [ginibreAngularBCHCommutator]
  have hZeroR (Z : M) : ginibreAngularBCHCommutator Z 0=0 := by simp [ginibreAngularBCHCommutator]
  have hErr (T : M) (ht : ‖T‖≤ A*(B*w)^2*(B*f)) : |rd T i|≤C*w^2 := by
    calc
      _ ≤ ‖T‖ := hRd _
      _ ≤ A*(B*w)^2*(B*f) := ht
      _ = (f*(A*B^3))*w^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _)
  refine ⟨?_,?_,?_,?_⟩
  · rw [ginibreAngularLocalLeftCommutator,Matrix.smul_apply,ginibreAngularCommutatorCoordinateMatrix_apply]
    exact hCrd (-β₀) (by rwa [abs_neg]) _ hSY
  · rw [ginibreAngularLocalRightCommutator,Matrix.smul_apply,ginibreAngularCommutatorCoordinateMatrix_apply]
    exact hCrd β₁ hb₁ _ hSX
  · rw [ginibreAngularLocalLeftRemainder_apply]
    apply hErr
    have h := hLoc (β₀ • X) (β₁ • Y) K₀ 0 (B*w) hSX hSY hr
    simp only [add_zero,hZeroR,norm_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hK β₀ hb₀) (by positivity))
  · rw [ginibreAngularLocalRightRemainder_apply]
    apply hErr
    have h := hLoc (β₀ • X) (β₁ • Y) 0 K₁ (B*w) hSX hSY hr
    simp only [zero_add,add_zero,hZeroL,norm_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hK β₁ hb₁) (by positivity))

end NHBandPoisson
