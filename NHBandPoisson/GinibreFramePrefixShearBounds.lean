module

public import NHBandPoisson.GinibreFramePrefixRecursion
public import NHBandPoisson.GinibreFrameConditionalShear
public import NHBandPoisson.GinibreFrameClosingWeightBounds

/-! A closed shear prefix is the Gaussian weighted prefix plus the sum
of its constant row shift. The bordering equations propagate entry bounds. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "M" => Matrix D D ℂ
local notation "J" => D ⊕ Fin 1
local notation "V" => D → ℂ

theorem sum_ginibreFramePrefix_eq_sum_prefixBonds
    {A : Type*} [AddCommMonoid A] {L : ℕ} (x : Fin L → A) (i : Fin L) :
    (∑ j, ginibreFramePrefix x i j) = ∑ j ∈ prefixBonds i, x j := by
  classical
  apply Finset.sum_bij (fun j _ ↦ (⟨j.val,j.isLt.trans i.isLt⟩ : Fin L))
  · intro j _
    simpa only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and] using j.isLt
  · intro a _ b _ he
    exact Fin.ext (congrArg (fun j : Fin L ↦ j.val) he)
  · intro a ha
    have h : a.val < i.val := by simpa only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and] using ha
    exact ⟨⟨a.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · intros
    rfl

theorem norm_ginibreShiftedWeightedShear_prefix_le_add
    (E : I → M) (x : R → T) (c : V) {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hc : ∀ a, ‖c a‖≤A) (hE : ∀ i a b, ‖E i a b‖≤B)
    (i : I) (b : D) :
    ‖∑ j, ginibreFramePrefix (fun t ↦ ((ginibreTangentConjugateShearRow x t+c) ᵥ* E t) b) i j‖ ≤
      ‖∑ t ∈ prefixBonds i, (ginibreTangentConjugateShearRow x t ᵥ* E t) b‖ + (n+1:ℝ)*(k:ℝ)*A*B := by
  rw [sum_ginibreFramePrefix_eq_sum_prefixBonds]
  simp only [add_vecMul,Pi.add_apply,Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hPt (t : I) : ‖(c ᵥ* E t) b‖≤(k:ℝ)*A*B := by
    change ‖∑ a, c a*E t a b‖≤_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : D ↦ A*B) fun a _ ↦ ?_).trans_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul (hc a) (hE t a b) (norm_nonneg _) hA
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ hPt t).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hC : ((prefixBonds i).card:ℝ)≤(n+1:ℝ) := by
    rw [card_prefixBonds]
    have h : (i.val:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
    simpa only [Nat.cast_add,Nat.cast_one] using h
  exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)

theorem norm_ginibreShiftedWeightedShear_prefix_le
    (E : I → M) (x : R → T) (c : V) {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hc : ∀ a, ‖c a‖≤A) (hE : ∀ i a b, ‖E i a b‖≤B)
    (i : I) (b : D) :
    ‖∑ j, ginibreFramePrefix (fun t ↦ ((ginibreTangentConjugateShearRow x t+c) ᵥ* E t) b) i j‖ ≤
      ginibreWeightedShearPrefixEnvelope E b x + (n+1:ℝ)*(k:ℝ)*A*B :=
  (norm_ginibreShiftedWeightedShear_prefix_le_add E x c hA hB hc hE i b).trans
    (add_le_add_left (norm_ginibreWeightedShear_prefix_le E b x i) _)

theorem norm_ginibreFrameRow_sub_one_entry_le
    (H : Mˣ) {d A B D₀ : ℝ} (u : V)
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D₀) (hd : |d|≤D₀)
    (hH : ∀ a b, ‖(H.val-1) a b‖≤A) (hu : ∀ b, ‖u b‖≤B) (a b : J) :
    ‖(ginibreFrameRow H d u-1) a b‖≤A+D₀*Real.exp D₀+(k:ℝ)*B*(1+A) := by
  have hU : 0≤(k:ℝ)*B*(1+A) := by positivity
  have hDiag : ‖(Real.exp d:ℂ)-1‖≤D₀*Real.exp D₀ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_exp_sub_one_le_linear d).trans
      (mul_le_mul hd (Real.exp_le_exp.mpr hd) (Real.exp_nonneg _) hD)
  have hVec (b : D) : ‖(u ᵥ* H.val) b‖≤(k:ℝ)*B*(1+A) := by
    change ‖∑ a, u a*H.val a b‖≤_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : D ↦ B*(1+A)) fun a _ ↦ ?_).trans_eq ?_)
    · have he : (H.val-1) a b+(1:M) a b=H.val a b := by rw [Matrix.sub_apply,sub_add_cancel]
      have h := norm_add_le ((H.val-1) a b) ((1:M) a b)
      rw [he] at h
      have h' := h.trans ((add_le_add (hH a b) (norm_ginibreFrameOne_entry_le a b)).trans_eq (add_comm _ _))
      rw [norm_mul]
      exact mul_le_mul (hu a) h' (norm_nonneg _) hB
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
  rcases a with a|a <;> rcases b with b|b
  · change ‖H.val a b-(1:Matrix J J ℂ) (.inl a) (.inl b)‖≤_
    have hEq : H.val a b-(1:Matrix J J ℂ) (.inl a) (.inl b)=(H.val-1) a b := by
      simp [Matrix.sub_apply,Matrix.one_apply]
    rw [hEq]
    exact (hH a b).trans (by linarith only [mul_nonneg hD (Real.exp_nonneg D₀),hU])
  · simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,
      Matrix.one_apply_ne Sum.inl_ne_inr,sub_zero,norm_zero]
    positivity
  · simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₂₁,Matrix.replicateRow_apply,
      Matrix.one_apply_ne Sum.inr_ne_inl,sub_zero]
    exact (hVec b).trans (by linarith only [hA,mul_nonneg hD (Real.exp_nonneg D₀)])
  · have he : a=b := Subsingleton.elim _ _
    subst b
    simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact hDiag.trans (by linarith only [hA,hU])

theorem norm_ginibreFrameRow_inverse_sub_one_entry_le
    (H : Mˣ) {d A B D₀ : ℝ} (u : V)
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D₀) (hd : |d|≤D₀)
    (hH : ∀ a b, ‖((H⁻¹:Mˣ).val-1) a b‖≤A) (hu : ∀ b, ‖u b‖≤B) (a b : J) :
    ‖((ginibreFrameRow H d u)⁻¹-1) a b‖≤A+D₀*Real.exp D₀+Real.exp D₀*B := by
  have he : ‖(Real.exp (-d):ℂ)‖≤Real.exp D₀ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs d).trans hd)
  have hDiag : ‖(Real.exp (-d):ℂ)-1‖≤D₀*Real.exp D₀ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := abs_exp_sub_one_le_linear (-d)
    rw [abs_neg] at h
    exact h.trans (mul_le_mul hd (Real.exp_le_exp.mpr hd) (Real.exp_nonneg _) hD)
  have hVec : (-(Real.exp (-d):ℂ) • (u ᵥ* H.val)) ᵥ* (H⁻¹:Mˣ).val =
      -(Real.exp (-d):ℂ) • u := by
    rw [smul_vecMul,vecMul_vecMul]
    simp only [Units.mul_inv,vecMul_one]
  rw [ginibreFrameRow_inverse]
  rcases a with a|a <;> rcases b with b|b
  · change ‖(H⁻¹:Mˣ).val a b-(1:Matrix J J ℂ) (.inl a) (.inl b)‖≤_
    have hEq : (H⁻¹:Mˣ).val a b-(1:Matrix J J ℂ) (.inl a) (.inl b)=((H⁻¹:Mˣ).val-1) a b := by
      simp [Matrix.sub_apply,Matrix.one_apply]
    rw [hEq]
    have hd₀ := mul_nonneg hD (Real.exp_nonneg D₀)
    have hb₀ := mul_nonneg (Real.exp_nonneg D₀) hB
    exact (hH a b).trans (by linarith only [hd₀,hb₀])
  · simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,
      Matrix.one_apply_ne Sum.inl_ne_inr,sub_zero,norm_zero]
    positivity
  · simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₂₁,Matrix.replicateRow_apply,
      Matrix.one_apply_ne Sum.inr_ne_inl,sub_zero,← neg_smul,hVec,Pi.smul_apply,norm_smul,norm_neg]
    exact (mul_le_mul he (hu b) (norm_nonneg _) (Real.exp_nonneg _)).trans
      (by linarith only [hA,mul_nonneg hD (Real.exp_nonneg D₀)])
  · have he' : a=b := Subsingleton.elim _ _
    subst b
    simp only [ginibreFrameRow,Matrix.sub_apply,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact hDiag.trans (by linarith only [hA,mul_nonneg (Real.exp_nonneg D₀) hB])

end NHBandPoisson
