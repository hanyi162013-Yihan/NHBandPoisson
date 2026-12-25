module

public import NHBandPoisson.GinibreMicroscopicSourceBounds

/-! The deterministic source remainder at the microscopic scale. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem exists_norm_ginibreMicroscopicSource_remainder_le_uniform (hk : 0<k) {A V : ℝ}
    (hA : 0≤A) (hV : 0≤V) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ (a : ℂ) (u : F → ℂ), ‖a‖≤A → ‖u‖≤V → ∀ l : ℕ, 3≤l+1 →
      ∀ (Y : Fin (l+1) → U) (ξ : Fin (l+1) → M), ∀ (hξ : ∀ i, (ξ i).IsHermitian),
      (∀ i, ginibreMatrixOperatorNorm (ξ i)≤δ) →
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      ∀ W : ℝ, 0<W →
      let N := W*((l:ℝ)+1)
      let ε := (Real.sqrt N)⁻¹
      let D := Matrix.diagonal u
      let z (j : F) := a+(ε:ℂ)*u j
      let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
      let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
      let b := star a*D.trace+a*star D.trace
      ‖(W:ℂ)*(∑ i, ((ginibreRingRadialShift z Y i).trace - (‖a‖^2:ℝ) • ((Γ i)⁻¹).trace)) -
        ((Real.sqrt N:ℝ):ℂ)*b - (l+1:ℂ)⁻¹*(∑ i, (Z i*Dᴴ).trace)‖ ≤
        C*((W*ε)*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) +
          C*(((l:ℝ)+1)⁻¹*∑ i, ginibreMatrixOperatorNorm (ξ i)) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_norm_ginibreMicroscopicSource_errors_le_uniform (k:=k) hk hA hV
  refine ⟨δ,C,hδ,hC,fun a u ha hu l hl Y ξ hξ hSize hY W hW ↦ ?_⟩
  let D := Matrix.diagonal u
  have hD : ‖D‖≤V := by unfold D; rwa [Matrix.norm_diagonal]
  let L := (l:ℝ)+1
  let N := W*L
  let ε := (Real.sqrt N)⁻¹
  let z (j : F) := a+(ε:ℂ)*u j
  let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
  let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
  let B (i : Fin (l+1)) := ginibreMicroscopicLinearSource a D (Y i)
  let b := star a*D.trace+a*star D.trace
  obtain ⟨hUnit,hLin,hQuad⟩ := h a D ha hD l hl Y ξ hξ hSize hY
  let A₁ := ∑ i, (B i*(Γ i)⁻¹).trace
  let A₂ := ∑ i, (Z i*(Γ i)⁻¹*Dᴴ).trace
  let A₀ := ∑ i, (Z i*Dᴴ).trace
  have hExp :
      (∑ i, ((ginibreRingRadialShift z Y i).trace-(‖a‖^2:ℝ) • ((Γ i)⁻¹).trace)) =
        (ε:ℂ)*A₁+(ε:ℂ)^2*A₂ := by
    have hSite (i : Fin (l+1)) :
        (ginibreRingRadialShift z Y i).trace =
          (‖a‖^2:ℝ) • ((Γ i)⁻¹).trace+(ε:ℂ)*(B i*(Γ i)⁻¹).trace+
            (ε:ℂ)^2*(Z i*(Γ i)⁻¹*Dᴴ).trace :=
      trace_ginibreRingRadialShift_microscopic a ε u Y i (hUnit i)
    dsimp only [A₁,A₂]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hSite]
    abel
  have hL : 0<L := by dsimp only [L]; positivity
  have hN : 0<N := mul_pos hW hL
  have hS : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
  have hε : 0<ε := inv_pos.mpr hS
  have hSsq : (Real.sqrt N)^2=W*L := Real.sq_sqrt hN.le
  have hScale₁ : W*ε*L=Real.sqrt N := by
    unfold ε
    have h1 : W*(Real.sqrt N)⁻¹*L = (W*L)/(Real.sqrt N) := by ring
    rw [h1,← hSsq,pow_two,mul_div_cancel_right₀ _ hS.ne']
  have hScale₂ : W*ε^2=L⁻¹ := by
    unfold ε
    rw [inv_pow,hSsq,_root_.mul_inv_rev,← mul_assoc]
    rw [mul_comm W L⁻¹,mul_assoc,mul_inv_cancel₀ hW.ne',mul_one]
  have hCastL : (L:ℂ)=(l+1:ℂ) := by simp [L]
  have hScale₁' : (W:ℂ)*(ε:ℂ)*(l+1:ℂ)=(Real.sqrt N:ℂ) := by
    rw [← hCastL,← Complex.ofReal_mul,← Complex.ofReal_mul,hScale₁]
  have hScale₂' : (W:ℂ)*(ε:ℂ)^2=(l+1:ℂ)⁻¹ := by
    rw [← hCastL,← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_mul,hScale₂]
  change ‖(W:ℂ)*(∑ i, ((ginibreRingRadialShift z Y i).trace-(‖a‖^2:ℝ) • ((Γ i)⁻¹).trace)) -
    (Real.sqrt N:ℂ)*b-(l+1:ℂ)⁻¹*A₀‖≤
      C*((W*ε)*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) +
        C*(L⁻¹*∑ i, ginibreMatrixOperatorNorm (ξ i))
  rw [hExp,← hScale₁',← hScale₂']
  have hForm :
      (W:ℂ)*((ε:ℂ)*A₁+(ε:ℂ)^2*A₂) -
        (W:ℂ)*(ε:ℂ)*(l+1:ℂ)*b-(W:ℂ)*(ε:ℂ)^2*A₀ =
        ((W:ℂ)*(ε:ℂ))*(A₁-(l+1:ℂ)*b)+((W:ℂ)*(ε:ℂ)^2)*(A₂-A₀) := by ring
  rw [hForm]
  calc
    _ ≤ ‖((W:ℂ)*(ε:ℂ))*(A₁-(l+1:ℂ)*b)‖+‖((W:ℂ)*(ε:ℂ)^2)*(A₂-A₀)‖ := norm_add_le _ _
    _ = (W*ε)*‖A₁-(l+1:ℂ)*b‖+(W*ε^2)*‖A₂-A₀‖ := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hW.le,Real.norm_of_nonneg hε.le]
    _ ≤ (W*ε)*(C*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) +
      (W*ε^2)*(C*∑ i, ginibreMatrixOperatorNorm (ξ i)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLin (by positivity)) (mul_le_mul_of_nonneg_left hQuad (by positivity))
    _ = _ := by rw [hScale₂]; ring


theorem exists_norm_ginibreMicroscopicSource_remainder_le (hk : 0<k) (a : ℂ) (u : F → ℂ) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ (Y : Fin (l+1) → U) (ξ : Fin (l+1) → M), ∀ (hξ : ∀ i, (ξ i).IsHermitian),
      (∀ i, ginibreMatrixOperatorNorm (ξ i)≤δ) →
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      ∀ W : ℝ, 0<W →
      let N := W*((l:ℝ)+1)
      let ε := (Real.sqrt N)⁻¹
      let D := Matrix.diagonal u
      let z (j : F) := a+(ε:ℂ)*u j
      let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
      let Z (i : Fin (l+1)) := ginibreConjugatedSource D (Y i)
      let b := star a*D.trace+a*star D.trace
      ‖(W:ℂ)*(∑ i, ((ginibreRingRadialShift z Y i).trace - (‖a‖^2:ℝ) • ((Γ i)⁻¹).trace)) -
        ((Real.sqrt N:ℝ):ℂ)*b - (l+1:ℂ)⁻¹*(∑ i, (Z i*Dᴴ).trace)‖ ≤
        C*((W*ε)*∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) +
          C*(((l:ℝ)+1)⁻¹*∑ i, ginibreMatrixOperatorNorm (ξ i)) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_norm_ginibreMicroscopicSource_remainder_le_uniform
    (k:=k) hk (norm_nonneg a) (norm_nonneg u)
  exact ⟨δ,C,hδ,hC,h a u le_rfl le_rfl⟩

end NHBandPoisson
