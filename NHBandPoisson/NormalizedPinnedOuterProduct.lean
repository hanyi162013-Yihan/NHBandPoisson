module

public import NHBandPoisson.MatrixSquareMassProducts

/-! Normalize the active part of the pinned left-right outer product.
The pinned diagonal entry supplies a lower bound for the norm. -/

@[expose] public section

open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

noncomputable def normalizeByNorm {E : Type*} [Norm E] [SMul ℝ E] (x : E) : E :=
  ‖x‖⁻¹ • x

theorem norm_normalizeByNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : ‖x‖≠0) : ‖normalizeByNorm x‖=1 := by
  rw [normalizeByNorm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hx]

theorem norm_normalizeByNorm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 1≤‖x‖) (hy : 1≤‖y‖) :
    ‖normalizeByNorm x-normalizeByNorm y‖≤2*‖x-y‖ := by
  let a := ‖x‖
  let b := ‖y‖
  have ha : 0<a := zero_lt_one.trans_le hx
  have hb : 0<b := zero_lt_one.trans_le hy
  have he : normalizeByNorm x-normalizeByNorm y =
      a⁻¹ • (x-y) + (a⁻¹-b⁻¹) • y := by
    unfold normalizeByNorm
    change a⁻¹ • x-b⁻¹ • y = _
    rw [smul_sub,sub_smul]
    abel
  have h₁ : ‖a⁻¹ • (x-y)‖≤‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)
  have h₂ : ‖(a⁻¹-b⁻¹) • y‖≤‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    change |a⁻¹-b⁻¹| * b ≤ _
    rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp [ha.ne',hb.ne'],
      abs_div,abs_of_pos (mul_pos ha hb)]
    have hEq : |b-a| / (a*b) * b = |b-a| / a := by field_simp [ha.ne',hb.ne']
    rw [hEq]
    refine (div_le_self (abs_nonneg _) hx).trans ?_
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

variable {W ℓ : ℕ}

def activePinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r : BandVector W ℓ) : BandMatrix W ℓ :=
  fun x y ↦ if R x.1 y.1 then l x*r y else 0

theorem norm_entry_le_frobeniusNorm {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (i : I) (j : J) : ‖A i j‖≤‖A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq_eq_matrixSquareMass]
  exact norm_sq_le_matrixSquareMass A i j

theorem one_le_norm_activePinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r : BandVector W ℓ) (a : Site W ℓ) (ha : R a.1 a.1) (hl : l a=1) (hr : r a=1) :
    1≤‖activePinnedOuterProduct R l r‖ := by
  have h := norm_entry_le_frobeniusNorm (activePinnedOuterProduct R l r) a a
  simpa only [activePinnedOuterProduct,ite_eq_left ha,hl,hr,one_mul,norm_one] using h

noncomputable def normalizedPinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r : BandVector W ℓ) : BandMatrix W ℓ :=
  normalizeByNorm (activePinnedOuterProduct R l r)

theorem norm_normalizedPinnedOuterProduct (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (l r : BandVector W ℓ) (a : Site W ℓ) (ha : R a.1 a.1) (hl : l a=1) (hr : r a=1) :
    ‖normalizedPinnedOuterProduct R l r‖=1 :=
  norm_normalizeByNorm (zero_lt_one.trans_le (one_le_norm_activePinnedOuterProduct R l r a ha hl hr)).ne'

theorem norm_normalizedPinnedOuterProduct_sub_le (R S : Fin ℓ → Fin ℓ → Prop)
    [DecidableRel R] [DecidableRel S] (l r l' r' : BandVector W ℓ)
    (a : Site W ℓ) (hR : R a.1 a.1) (hS : S a.1 a.1)
    (hl : l a=1) (hr : r a=1) (hl' : l' a=1) (hr' : r' a=1) :
    ‖normalizedPinnedOuterProduct R l r-normalizedPinnedOuterProduct S l' r'‖≤
      2*‖activePinnedOuterProduct R l r-activePinnedOuterProduct S l' r'‖ :=
  norm_normalizeByNorm_sub_le (one_le_norm_activePinnedOuterProduct R l r a hR hl hr)
    (one_le_norm_activePinnedOuterProduct S l' r' a hS hl' hr')

theorem norm_trace_extractBlock_le_frobeniusNorm (A : BandMatrix W ℓ) (b : Fin ℓ) :
    ‖Matrix.trace (extractBlock A b b)‖≤(W:ℝ)*‖A‖ := by
  unfold Matrix.trace Matrix.diag
  calc
    _ ≤ ∑ j : Fin W, ‖A (b,j) (b,j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin W, ‖A‖ := Finset.sum_le_sum fun j _ ↦ norm_entry_le_frobeniusNorm A (b,j) (b,j)
    _ = _ := by simp [nsmul_eq_mul]

theorem trace_eq_sum_blockTrace (A : BandMatrix W ℓ) :
    Matrix.trace A=∑ b : Fin ℓ, Matrix.trace (extractBlock A b b) := by
  exact Fintype.sum_prod_type (fun i : Site W ℓ ↦ A i i)

end NHBandPoisson
