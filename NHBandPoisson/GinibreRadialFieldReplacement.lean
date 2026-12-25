module

public import NHBandPoisson.GinibreRadialTiltNormalization

/-! Telescoping gives exponential accuracy for the simultaneous replacement of all radial sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

universe u v

private theorem norm_prod_sub_prod_le_card_mul_pow {I : Type*} (s : Finset I)
    (f g : I → ℂ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (hfg : ∀ i ∈ s, ‖f i-g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ (s.card:ℝ)*B^s.card*δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hM : ∀ j ∈ s, j ∈ insert i s := fun _ hj ↦ Finset.mem_insert_of_mem hj
    have hOld := hf i (Finset.mem_insert_self i s)
    have hStep := hfg i (Finset.mem_insert_self i s)
    have hRest := ih (fun j hj ↦ hf j (hM j hj)) (fun j hj ↦ hg j (hM j hj))
      (fun j hj ↦ hfg j (hM j hj))
    let a := ∏ j ∈ s, f j
    let b := ∏ j ∈ s, g j
    have hb : ‖b‖ ≤ B^s.card := by
      unfold b
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (g j))
        (fun j hj ↦ hg j (hM j hj))).trans_eq (Finset.prod_const _)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    change ‖f i*a-g i*b‖ ≤ _
    rw [show f i*a-g i*b = f i*(a-b)+(f i-g i)*b by ring]
    calc
      _ ≤ ‖f i‖*‖a-b‖+‖f i-g i‖*‖b‖ := by
        simpa only [norm_mul] using norm_add_le (f i*(a-b)) ((f i-g i)*b)
      _ ≤ B*((s.card:ℝ)*B^s.card*δ)+δ*B^s.card := by gcongr
      _ ≤ B*((s.card:ℝ)*B^s.card*δ)+δ*B^s.card*B := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB)
      _ = _ := by push_cast; rw [pow_succ]; ring

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

/-- A finite sum of products of bounded-degree radial entry monomials can be replaced
simultaneously, with linear dependence on the sum of the absolute coefficients. -/
theorem exists_norm_ginibreRadialFieldReplacement_le_exp
    (hk : 0 < k) (p : ℕ) {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ D > 0, ∃ K ≥ 1,
      ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J],
      ∀ (n : ℕ), 4*p ≤ k+n →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ Ξ : I → M, (∀ i, ‖Ξ i-q • (1:M)‖ ≤ b) →
      ∀ (a : J → I → Fin p → Option (F × F)) (c : J → ℂ),
      let w : ℝ := ((k+n:ℕ):ℝ)
      ‖(∑ j, c j*∏ i, ginibreNormalizedRadialTest w n (Ξ i) (ginibreRadialMonomial (a j i)))-
        ∑ j, c j*∏ i, ∫ A, ginibreRadialMonomial (a j i) (A-Ξ i)
          ∂ginibreScaledWishartLaw w (k+n) k‖ ≤
        (∑ j, ‖c j‖)*(Fintype.card I:ℝ)*K^(Fintype.card I)*(D*Real.exp (-σ*w)) := by
  obtain ⟨b,hb,σ,hσ,D,hD,h⟩ := exists_norm_ginibreRadialTranslation_le_exp hk p
    (show (0:ℝ)≤1 by norm_num) hqMax₀ hqMax
  let K₀ := (2+qMax)^p*Real.exp (2*(k:ℝ)*(p:ℝ))
  let K := 1+K₀+D
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨min b 1,lt_min hb zero_lt_one,σ,hσ,D,hD,K,hK,?_⟩
  intro I J _ _ n hp q hq hq' Ξ hΞ a c w
  have hw : 0 < w := Nat.cast_pos.mpr (by omega)
  let A (j : J) (i : I) := ginibreNormalizedRadialTest w n (Ξ i) (ginibreRadialMonomial (a j i))
  let B (j : J) (i : I) := ∫ R, ginibreRadialMonomial (a j i) (R-Ξ i)
    ∂ginibreScaledWishartLaw w (k+n) k
  let δ := D*Real.exp (-σ*w)
  have hδ : 0 ≤ δ := by positivity
  have hδD : δ ≤ D := by
    have hExp : Real.exp (-σ*w) ≤ 1 := Real.exp_le_one_iff.mpr
      (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hσ.le hw.le))
    exact mul_le_of_le_one_right hD.le hExp
  have hΞ' (i : I) : ‖Ξ i‖ ≤ 1+qMax := by
    let _ : Nonempty F := ⟨⟨0,hk⟩⟩
    rw [show Ξ i = (Ξ i-q • (1:M))+q • (1:M) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq,norm_one,mul_one]
    exact add_le_add ((hΞ i).trans (min_le_right _ _)) hq'
  have hStep (j : J) (i : I) : ‖A j i-B j i‖ ≤ δ := by
    have hP := differentiable_ginibreRadialMonomial (a j i)
    have hGrow (R : M) : ‖ginibreRadialMonomial (a j i) R‖ ≤ 1*(1+‖R‖)^p := by
      simpa only [one_mul] using norm_ginibreRadialMonomial_le (a j i) R
    unfold A
    rw [ginibreNormalizedRadialTest_eq_integral w hw n (Ξ i) _ hP.continuous.measurable]
    exact h n hp _ hP hGrow q hq hq' (Ξ i) ((hΞ i).trans (min_le_left _ _))
  have hB (j : J) (i : I) : ‖B j i‖ ≤ K₀ := by
    have hM := norm_integral_ginibreWishart_shifted_monomial_le (k+n) hk (by omega)
      (show 2*p ≤ k+n by omega) (a j i) (Ξ i) (hΞ' i)
    have hEq : (1:ℝ)+(1+qMax)=2+qMax := by ring
    rw [hEq] at hM
    exact hM
  have hA (j : J) (i : I) : ‖A j i‖ ≤ K := by
    have h := norm_add_le (A j i-B j i) (B j i)
    rw [sub_add_cancel] at h
    unfold K
    linarith only [h,hStep j i,hB j i,hδD]
  have hProd (j : J) : ‖(∏ i, A j i)-(∏ i, B j i)‖ ≤
      (Fintype.card I:ℝ)*K^(Fintype.card I)*δ := by
    have h := norm_prod_sub_prod_le_card_mul_pow Finset.univ (A j) (B j) hK hδ
      (fun i _ ↦ hA j i) (fun i _ ↦ (hB j i).trans (by unfold K; linarith))
      (fun i _ ↦ hStep j i)
    simpa only [Finset.card_univ] using h
  change ‖(∑ j, c j*∏ i, A j i)-∑ j, c j*∏ i, B j i‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ j, ‖c j*((∏ i, A j i)-(∏ i, B j i))‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖*((Fintype.card I:ℝ)*K^(Fintype.card I)*δ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hProd j) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold δ; ring

end NHBandPoisson
