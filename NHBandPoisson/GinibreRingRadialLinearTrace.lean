module

public import NHBandPoisson.GinibreAngularInverseLinear
public import NHBandPoisson.GinibreRingRadialTraceOffset

/-! The first-order angular contribution to the translated radial trace
telescopes. Its remaining trace differs from the radial fluctuation by
a quadratic angular error and a microscopic offset error. -/

@[expose] public noncomputable section

open Matrix BigOperators
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

set_option maxHeartbeats 4500000 in
theorem exists_norm_sum_ginibreRingRadialLinearTrace_le (hk : 0<k) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ (z : Fin k → ℂ) (a : ℂ), ‖a‖≤1 → (∀ j, ‖z j‖≤1) →
      ∀ ρ : ℝ, 0≤ρ → (∀ j, ‖z j-a‖≤ρ) →
      ∀ (Y : Fin (l+1) → U) (Ξ S : Fin (l+1) → M),
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      ∀ r : Fin (l+1) → ℝ, (∀ i, 0≤r i ∧ r i≤ε) →
      (∀ i, ginibreMatrixOperatorNorm (Ξ i)≤r i ∧
        ginibreMatrixOperatorNorm (Ξ ((finRotate (l+1)).symm i))≤r i) →
      let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
      let R₁ (i : Fin (l+1)) := S i-ginibreRingRadialShift z Y i-Δ • (1:M)
      ‖(∑ i, (R₁ i).trace)-(∑ i, (S i-1).trace)‖≤C*((l+1:ℝ)*ρ+∑ i, (r i)^2) := by
  obtain ⟨ε₀,K,hε₀,hK,H⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
  let ε := min ε₀ K⁻¹
  let C := 4*(k:ℝ)^5+(k:ℝ)*K
  have hC : 0<C := by unfold C; positivity
  refine ⟨ε,C,lt_min hε₀ (inv_pos.mpr hK),hC,?_⟩
  intro l hl z a ha hz ρ hρ hOff Y Ξ S hΞ hY r hr hSize Δ R₁
  let p := (finRotate (l+1)).symm
  let w : ℂ := ((‖a‖^2:ℝ):ℂ)
  let Γ (i : Fin (l+1)) := ginibreRingRadialAngularFactor Y i
  let D (i : Fin (l+1)) := ginibreAngularDevLinear (Ξ (p i)) (Ξ i)
  have hw : ‖w‖≤1 := by
    unfold w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hD : (∑ i, D i)=0 := by
    unfold D ginibreAngularDevLinear
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,Equiv.sum_comp p Ξ,sub_self,smul_zero]
  have hOne : ‖(1:M)‖≤1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    by_cases he : i=j <;> simp [Matrix.one_apply,he]
  have hLocal (i : Fin (l+1)) :
      IsUnit (Γ i).det ∧ ‖(Γ i)⁻¹‖≤2 ∧ ‖(Γ i)⁻¹-1+D i‖≤K*(r i)^2 := by
    have hEq := ginibreRingRadialAngularFactor_eq_exponentialDeviation hl Y Ξ hΞ hY i
    obtain ⟨hΓ,hErr,hNorm⟩ := H (Ξ (p i)) (Ξ i) (r i) (hr i).1
      ((hr i).2.trans (min_le_left _ _)) (hSize i).2 (hSize i).1
    have hN := (hNorm.trans (mul_le_mul_of_nonneg_left ((hr i).2.trans (min_le_right _ _)) hK.le))
    have ht : K*K⁻¹=1 := mul_inv_cancel₀ hK.ne'
    refine ⟨by simpa only [Γ,hEq] using hΓ,?_,by simpa only [Γ,hEq,D] using hErr⟩
    change ‖(Γ i)⁻¹‖≤2
    rw [show (Γ i)⁻¹=(Γ i)⁻¹-1+1 by abel]
    have he : ‖(Γ i)⁻¹-1‖≤1 := by simpa only [Γ,hEq,ht] using hN
    exact (norm_add_le _ _).trans ((add_le_add he hOne).trans_eq (by norm_num))
  have hRad (i : Fin (l+1)) :
      ‖(ginibreRingRadialShift z Y i).trace-w*(k:ℂ)+w*(D i).trace‖≤
        4*(k:ℝ)^5*ρ+(k:ℝ)*K*(r i)^2 := by
    obtain ⟨hΓ,hInv,hErr⟩ := hLocal i
    have hOff' := norm_trace_ginibreRingRadialShift_sub_scalarAngular_le z a Y i hΓ hInv hz ha hρ hOff
    have hTrace := (norm_trace_le_card_mul_entrywise_norm ((Γ i)⁻¹-1+D i)).trans
      (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg k))
    have hSplit : (ginibreRingRadialShift z Y i).trace-w*(k:ℂ)+w*(D i).trace=
      ((ginibreRingRadialShift z Y i).trace-w*((Γ i)⁻¹).trace)+w*((Γ i)⁻¹-1+D i).trace := by
      rw [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin]
      ring
    rw [hSplit]
    apply (norm_add_le _ _).trans
    apply add_le_add hOff'
    rw [norm_mul]
    calc
      _ ≤ 1*((k:ℝ)*(K*(r i)^2)) := mul_le_mul hw hTrace (norm_nonneg _) zero_le_one
      _ = _ := by ring
  have hSum :
      (∑ i, (R₁ i).trace)-(∑ i, (S i-1).trace)=
        -(∑ i, ((ginibreRingRadialShift z Y i).trace-w*(k:ℂ)+w*(D i).trace)) := by
    have heD : (∑ i, (D i).trace)=0 := by rw [← Matrix.trace_sum,hD,Matrix.trace_zero]
    have he (i : Fin (l+1)) :
        (R₁ i).trace-(S i-1).trace=-((ginibreRingRadialShift z Y i).trace-w*(k:ℂ)) := by
      simp only [R₁,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin]
      have hΔ : Δ=1-w := by unfold Δ w; push_cast; rfl
      rw [hΔ]
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [he,Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum,heD,mul_zero,add_zero]
  rw [hSum,norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hRad i).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  unfold C
  have hA := mul_nonneg (show 0≤4*(k:ℝ)^5 by positivity)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (r i))
  have hB := mul_nonneg (show 0≤(k:ℝ)*K by positivity) (show 0≤(l+1:ℝ)*ρ by positivity)
  push_cast
  nlinarith only [hA,hB]

end NHBandPoisson
