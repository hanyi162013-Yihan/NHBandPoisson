module

public import NHBandPoisson.GinibreIncrementLogChart

/-! Uniform contraction for the matrix logarithm recursion in Lemma 11.22. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator NNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreIncrementRecursionStep (β₀ β₁ : ℝ) (x z : M) : M :=
  β₁⁻¹ • ginibreHermitianLogProduct ((-β₀) • x) z

theorem exists_ginibreIncrementRecursion_control {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ r s : ℝ, ∃ η : ℝ≥0, 0 < r ∧ 0 < s ∧ η < 1 ∧
      ∀ β₀ β₁ : ℝ, β₀+β₁=1 → 1/2≤β₁ → |(-β₀)/β₁|≤ρ →
        (∀ x z : M, ‖x‖≤r → ‖z‖≤s → ‖ginibreIncrementRecursionStep β₀ β₁ x z‖≤r) ∧
        (∀ x y z : M, ‖x‖≤r → ‖y‖≤r → ‖z‖≤s →
          ‖ginibreIncrementRecursionStep β₀ β₁ x z-ginibreIncrementRecursionStep β₀ β₁ y z‖≤
            η*‖x-y‖) ∧
        (∀ x z : M, x.IsHermitian → z.IsHermitian → ‖x‖≤r → ‖z‖≤s →
          (ginibreIncrementRecursionStep β₀ β₁ x z).IsHermitian) ∧
        (∀ z : M, ‖z‖≤s → ginibreIncrementRecursionStep β₀ β₁ 0 z=β₁⁻¹ • z) ∧
        (∀ x z : M, ‖x‖≤r → ‖z‖≤s →
          ginibreMatrixExponential (Complex.I • (β₁ • ginibreIncrementRecursionStep β₀ β₁ x z)) =
            ginibreMatrixExponential (Complex.I • ((-β₀) • x)) *
              ginibreMatrixExponential (Complex.I • z)) := by
  let ε := (1-ρ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let η : ℝ≥0 := ⟨(1+ρ)/2,by linarith⟩
  have hη : η < 1 := by change (1+ρ)/2 < 1; linarith
  have hηρ : (1+ε)*ρ ≤ (η:ℝ) := by
    change (1+(1-ρ)/2)*ρ ≤ (1+ρ)/2
    nlinarith [sq_nonneg (1-ρ)]
  obtain ⟨δ₁,hδ₁,hLip⟩ := exists_ginibreHermitianLogProduct_partial_lipschitz (k:=k) hε
  obtain ⟨δ₂,hδ₂,hExp,hHerm,hId⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let B := 1/(1-ρ)
  have hB : 0 < B := one_div_pos.mpr (sub_pos.mpr hρ₁)
  let r := δ/(2*(1+B))
  have hr : 0 < r := div_pos hδ (by positivity)
  let s := (1-(η:ℝ))*r/2
  have hηReal : (η:ℝ) < 1 := hη
  have hs : 0 < s := div_pos (mul_pos (sub_pos.mpr hηReal) hr) (by norm_num)
  have hrδ : r < δ := (div_lt_iff₀ (by positivity : 0 < 2*(1+B))).mpr (by nlinarith)
  have hsδ : s < δ := by
    apply (show s ≤ r by dsimp [s]; nlinarith [mul_nonneg η.coe_nonneg hr.le]).trans_lt hrδ
  refine ⟨r,s,η,hr,hs,hη,fun β₀ β₁ hsum hβ₁ hratio ↦ ?_⟩
  have hβ : 0 < β₁ := by linarith
  have hRatio : β₁⁻¹*|β₀| ≤ ρ := by
    rw [abs_div,abs_neg,abs_of_pos hβ,div_eq_mul_inv,mul_comm] at hratio
    exact hratio
  have hβ₀ : |β₀| ≤ B := by
    have hAbs : |β₀| ≤ ρ*β₁ := by
      apply (div_le_iff₀ hβ).mp
      simpa only [div_eq_mul_inv,mul_comm] using hRatio
    have hβB : β₁ ≤ B := by
      apply (le_div_iff₀ (sub_pos.mpr hρ₁)).mpr
      linarith [neg_le_abs β₀]
    exact (hAbs.trans (mul_le_mul_of_nonneg_left hβB hρ₀)).trans
      (mul_le_of_le_one_left hB.le hρ₁.le)
  have hxSmall (x : M) (hx : ‖x‖ ≤ r) : ‖(-β₀) • x‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    calc
      _ ≤ B*r := mul_le_mul hβ₀ hx (norm_nonneg _) hB.le
      _ < δ := by
        dsimp only [r]
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ (by positivity : 0 < 2*(1+B))).mpr (by nlinarith)
  have hzSmall {z : M} (hz : ‖z‖ ≤ s) : ‖z‖ < δ := hz.trans_lt hsδ
  have hContract (x y z : M) (hx : ‖x‖≤r) (hy : ‖y‖≤r) (hz : ‖z‖≤s) :
      ‖ginibreIncrementRecursionStep β₀ β₁ x z-ginibreIncrementRecursionStep β₀ β₁ y z‖ ≤
        (η:ℝ)*‖x-y‖ := by
    have h := hLip ((-β₀) • x) ((-β₀) • y) z
      ((hxSmall x hx).trans_le (min_le_left _ _))
      ((hxSmall y hy).trans_le (min_le_left _ _))
      ((hzSmall hz).trans_le (min_le_left _ _))
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg] at h
    unfold ginibreIncrementRecursionStep
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)).trans ?_
    calc
      _ = ((1+ε)*(β₁⁻¹*|β₀|))*‖x-y‖ := by ring
      _ ≤ (η:ℝ)*‖x-y‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hRatio (by linarith)).trans hηρ) (norm_nonneg _)
  have hAtZero (z : M) (hz : ‖z‖≤s) :
      ginibreIncrementRecursionStep β₀ β₁ 0 z=β₁⁻¹ • z := by
    rw [ginibreIncrementRecursionStep,smul_zero,hId z ((hzSmall hz).trans_le (min_le_right _ _))]
  refine ⟨fun x z hx hz ↦ ?_,hContract,fun x z hxH hzH hx hz ↦ ?_,hAtZero,fun x z hx hz ↦ ?_⟩
  · have hInv : β₁⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hβ).mpr (by linarith)
    calc
      ‖ginibreIncrementRecursionStep β₀ β₁ x z‖ ≤
          ‖ginibreIncrementRecursionStep β₀ β₁ x z-ginibreIncrementRecursionStep β₀ β₁ 0 z‖+
            ‖ginibreIncrementRecursionStep β₀ β₁ 0 z‖ := norm_le_norm_sub_add _ _
      _ ≤ (η:ℝ)*‖x‖+β₁⁻¹*‖z‖ := by
        rw [hAtZero _ hz,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
        have h := hContract x 0 z hx (by simpa using hr.le) hz
        simpa only [sub_zero,hAtZero _ hz] using add_le_add_left h (β₁⁻¹*‖z‖)
      _ ≤ (η:ℝ)*r+2*s := add_le_add
        (mul_le_mul_of_nonneg_left hx η.coe_nonneg) (mul_le_mul hInv hz (norm_nonneg _) (by norm_num))
      _ = r := by dsimp [s]; ring
  · exact (hHerm _ _ (hxH.smul (IsSelfAdjoint.all (-β₀))) hzH
      ((hxSmall x hx).trans_le (min_le_right _ _)) ((hzSmall hz).trans_le (min_le_right _ _))).smul
        (IsSelfAdjoint.all β₁⁻¹)
  · rw [ginibreIncrementRecursionStep,smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
    exact hExp _ _ ((hxSmall x hx).trans_le (min_le_right _ _))
      ((hzSmall hz).trans_le (min_le_right _ _))

end NHBandPoisson
