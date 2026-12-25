module

public import NHBandPoisson.GinibreAngularInverseLinear

/-! The centered microscopic source has a quadratic linear-source error and a linear quadratic-source error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem norm_ginibreConjugatedSource_le (D : M) (u : U) :
    ‖ginibreConjugatedSource D u‖≤(k:ℝ)^2*‖D‖ := by
  have hU : ‖u.val‖≤1 := (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one u)
  have hA : ‖u.valᴴ‖≤1 := by rwa [Matrix.norm_conjTranspose]
  unfold ginibreConjugatedSource
  calc
    _ ≤ (k:ℝ)*‖u.valᴴ*D‖*‖u.val‖ := norm_mul_matrix_entrywise_le _ _
    _ ≤ (k:ℝ)*((k:ℝ)*‖u.valᴴ‖*‖D‖)*‖u.val‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (by positivity)) (norm_nonneg _)
    _ ≤ (k:ℝ)*((k:ℝ)*1*‖D‖)*1 := by gcongr
    _ = _ := by ring

private theorem norm_ginibreMicroscopicLinearSource_le (a : ℂ) (D : M) (u : U) :
    ‖ginibreMicroscopicLinearSource a D u‖≤‖a‖*((k:ℝ)^2+1)*‖D‖ := by
  unfold ginibreMicroscopicLinearSource
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_star,Matrix.norm_conjTranspose]
  calc
    _ ≤ ‖a‖*((k:ℝ)^2*‖D‖)+‖a‖*‖D‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_ginibreConjugatedSource_le D u) (norm_nonneg _)) le_rfl
    _ = _ := by ring

theorem exists_norm_ginibreMicroscopicSource_errors_le_uniform (hk : 0<k) {A V : ℝ}
    (hA : 0≤A) (hV : 0≤V) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ (a : ℂ) (D : M), ‖a‖≤A → ‖D‖≤V → ∀ l : ℕ, 3≤l+1 →
      ∀ (Y : Fin (l+1) → U) (ξ : Fin (l+1) → M), ∀ (hξ : ∀ i, (ξ i).IsHermitian),
      (∀ i, ginibreMatrixOperatorNorm (ξ i)≤δ) →
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
      let B (i : Fin (l+1)) := ginibreMicroscopicLinearSource a D (Y i)
      let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
      let b := star a*D.trace+a*star D.trace
      (∀ i, IsUnit (Γ i).det) ∧
      ‖(∑ i, (B i*(Γ i)⁻¹).trace)-(l+1:ℂ)*b‖≤
        C*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2 ∧
      ‖(∑ i, (Z i*(Γ i)⁻¹*Dᴴ).trace)-(∑ i, (Z i*Dᴴ).trace)‖≤
        C*∑ i, ginibreMatrixOperatorNorm (ξ i) := by
  obtain ⟨δ,K,hδ,hK,hInverse⟩ := exists_norm_ginibreAngularInverse_sub_linear_le (k:=k) hk
  let b₁ := (k:ℝ)^2*A*((k:ℝ)^2+1)*V*K
  let b₂ := (k:ℝ)^5*V^2*K
  let C := 2*(b₁+b₂)+1
  have hb₁ : 0≤b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0≤b₂ := by dsimp [b₂]; positivity
  have hC : 0<C := by dsimp only [C]; linarith
  refine ⟨δ,C,hδ,hC,fun a D ha hD l hl Y ξ hξ hSmall hY ↦ ?_⟩
  let prev := (finRotate (l+1)).symm
  let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
  let lin (i : Fin (l+1)) := ginibreAngularDevLinear (ξ (prev i)) (ξ i)
  let B (i : Fin (l+1)) := ginibreMicroscopicLinearSource a D (Y i)
  let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
  let b := star a*D.trace+a*star D.trace
  let u (i : Fin (l+1)) := ginibreMatrixOperatorNorm (ξ i)
  let r (i : Fin (l+1)) := max (u (prev i)) (u i)
  let R (i : Fin (l+1)) := (Γ i)⁻¹-1+lin i
  have hu (i : Fin (l+1)) : 0≤u i := by
    open scoped Matrix.Norms.Operator in
      exact norm_nonneg (ξ i)
  have hr (i : Fin (l+1)) : 0≤r i := (hu i).trans (le_max_right _ _)
  have hΓ (i : Fin (l+1)) :
      IsUnit (Γ i).det ∧ ‖R i‖≤K*(r i)^2 ∧ ‖(Γ i)⁻¹-1‖≤K*r i := by
    have h := hInverse (ξ (prev i)) (ξ i) (r i) (hr i)
      (max_le (hSmall (prev i)) (hSmall i)) (le_max_left _ _) (le_max_right _ _)
    change IsUnit (Γ i).det ∧ ‖(Γ i)⁻¹-1+lin i‖≤K*(r i)^2 ∧ ‖(Γ i)⁻¹-1‖≤K*r i
    rw [show Γ i=_ from ginibreRingRadialAngularFactor_eq_exponentialDeviation hl Y ξ hξ hY i]
    exact h
  have hCancel : (∑ i, (B i*lin i).trace)=0 := by
    have h := sum_trace_ginibreMicroscopicLinearSource_diff_eq_zero prev a D Y ξ hξ hY
    simp only [lin,ginibreAngularDevLinear,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum]
    rw [show (∑ i, (B i*(ξ (prev i)-ξ i)).trace)=0 from h,mul_zero]
  have hTrB : (∑ i, (B i).trace)=(l+1:ℂ)*b := by
    simp only [B,trace_ginibreMicroscopicLinearSource,← show b=star a*D.trace+a*star D.trace from rfl,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hLinear :
      (∑ i, (B i*(Γ i)⁻¹).trace)-(l+1:ℂ)*b=∑ i, (B i*R i).trace := by
    have h (i : Fin (l+1)) : (B i*R i).trace =
        (B i*(Γ i)⁻¹).trace-(B i).trace+(B i*lin i).trace := by
      simp only [R,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_add,Matrix.trace_sub]
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,hTrB,hCancel,add_zero]
  have hQuadratic :
      (∑ i, (Z i*(Γ i)⁻¹*Dᴴ).trace)-(∑ i, (Z i*Dᴴ).trace) =
        ∑ i, (Z i*((Γ i)⁻¹-1)*Dᴴ).trace := by
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.trace_sub,Finset.sum_sub_distrib]
  have hB (i : Fin (l+1)) : ‖(B i*R i).trace‖≤b₁*(r i)^2 := by
    calc
      _ ≤ (k:ℝ)*‖B i*R i‖ := norm_trace_le_card_mul_entrywise_norm _
      _ ≤ (k:ℝ)*((k:ℝ)*‖B i‖*‖R i‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (by positivity)
      _ ≤ (k:ℝ)*((k:ℝ)*(‖a‖*((k:ℝ)^2+1)*‖D‖)*(K*(r i)^2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (norm_ginibreMicroscopicLinearSource_le a D (Y i))
            (by positivity)) (hΓ i).2.1 (norm_nonneg _) (by positivity)) (by positivity)
      _ ≤ (k:ℝ)*((k:ℝ)*(A*((k:ℝ)^2+1)*V)*(K*(r i)^2)) := by gcongr
      _ = _ := by dsimp only [b₁]; ring
  have hZ (i : Fin (l+1)) : ‖(Z i*((Γ i)⁻¹-1)*Dᴴ).trace‖≤b₂*r i := by
    let T := (Γ i)⁻¹-1
    calc
      _ ≤ (k:ℝ)*‖Z i*T*Dᴴ‖ := norm_trace_le_card_mul_entrywise_norm _
      _ ≤ (k:ℝ)*((k:ℝ)*‖Z i*T‖*‖Dᴴ‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (by positivity)
      _ ≤ (k:ℝ)*((k:ℝ)*((k:ℝ)*‖Z i‖*‖T‖)*‖D‖) := by
        rw [Matrix.norm_conjTranspose]
        gcongr
        exact norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*((k:ℝ)*((k:ℝ)*((k:ℝ)^2*‖D‖)*(K*r i))*‖D‖) := by
        have hT : ‖T‖≤K*r i := (hΓ i).2.2
        have hZ' : ‖Z i‖≤(k:ℝ)^2*‖D‖ := norm_ginibreConjugatedSource_le D (Y i)
        gcongr
      _ ≤ (k:ℝ)*((k:ℝ)*((k:ℝ)*((k:ℝ)^2*V)*(K*r i))*V) := by
        have ht : 0≤K*r i := mul_nonneg hK.le (hr i)
        gcongr
      _ = _ := by dsimp only [b₂]; ring
  have hRsum : (∑ i, r i)≤2*∑ i, u i := by
    calc
      _ ≤ ∑ i, (u (prev i)+u i) := Finset.sum_le_sum fun i _ ↦
        max_le (le_add_of_nonneg_right (hu i)) (le_add_of_nonneg_left (hu (prev i)))
      _ = _ := by rw [Finset.sum_add_distrib,prev.sum_comp u,two_mul]
  have hRsum₂ : (∑ i, (r i)^2)≤2*∑ i, (u i)^2 := by
    calc
      _ ≤ ∑ i, ((u (prev i))^2+(u i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        rcases le_total (u (prev i)) (u i) with h|h
        · change (max (u (prev i)) (u i))^2≤_
          rw [max_eq_right h]
          exact le_add_of_nonneg_left (sq_nonneg _)
        · change (max (u (prev i)) (u i))^2≤_
          rw [max_eq_left h]
          exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib,prev.sum_comp (fun i ↦ (u i)^2),two_mul]
  have hCb₁ : b₁*2≤C := by dsimp only [C]; linarith
  have hCb₂ : b₂*2≤C := by dsimp only [C]; linarith
  change (∀ i, IsUnit (Γ i).det) ∧
    ‖(∑ i, (B i*(Γ i)⁻¹).trace)-(l+1:ℂ)*b‖≤C*∑ i, (u i)^2 ∧
    ‖(∑ i, (Z i*(Γ i)⁻¹*Dᴴ).trace)-(∑ i, (Z i*Dᴴ).trace)‖≤C*∑ i, u i
  refine ⟨fun i ↦ (hΓ i).1,?_ ,?_⟩
  · rw [hLinear]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hB i).trans ?_)
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hRsum₂ hb₁
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCb₁ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)))
  · rw [hQuadratic]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hZ i).trans ?_)
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hRsum hb₂
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCb₂ (Finset.sum_nonneg fun i _ ↦ hu i))


theorem exists_norm_ginibreMicroscopicSource_errors_le (hk : 0<k) (a : ℂ) (D : M) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ (Y : Fin (l+1) → U) (ξ : Fin (l+1) → M), ∀ (hξ : ∀ i, (ξ i).IsHermitian),
      (∀ i, ginibreMatrixOperatorNorm (ξ i)≤δ) →
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
      let B (i : Fin (l+1)) := ginibreMicroscopicLinearSource a D (Y i)
      let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
      let b := star a*D.trace+a*star D.trace
      (∀ i, IsUnit (Γ i).det) ∧
      ‖(∑ i, (B i*(Γ i)⁻¹).trace)-(l+1:ℂ)*b‖≤
        C*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2 ∧
      ‖(∑ i, (Z i*(Γ i)⁻¹*Dᴴ).trace)-(∑ i, (Z i*Dᴴ).trace)‖≤
        C*∑ i, ginibreMatrixOperatorNorm (ξ i) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_norm_ginibreMicroscopicSource_errors_le_uniform
    hk (norm_nonneg a) (norm_nonneg D)
  exact ⟨δ,C,hδ,hC,h a D le_rfl le_rfl⟩

end NHBandPoisson
