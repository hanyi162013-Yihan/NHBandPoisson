module

public import NHBandPoisson.CrossoverRankOneRadialDeterminantTransfer

/-! The centered regular determinant may use the unshifted radial mean
one, with an error controlled by the total radial displacement. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem exists_norm_crossoverArcCenteredRadialDetRatio_sub_one_le :
    ∃ η K : ℝ, 0<η ∧ 0<K ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ (b y : Fin (l+1)→ℝ) (R : Fin (l+1)→ℂ) {ε : ℝ}, 0≤ε →
      (∀ i,|b i|≤η ∧ |y i|≤η) → (∀ i,‖R i-1‖≤ε) →
      K*(l+1:ℝ)*ε≤1 →
      let D := crossoverRankOneRegularSiteEdge b y R 0
      let D₀ := crossoverRankOneRegularSiteEdge b y 1 0
      IsUnit D.det ∧ IsUnit D₀.det ∧ ‖D.det/D₀.det-1‖≤2*K*(l+1:ℝ)*ε := by
  obtain ⟨C,K₀,η,_,hK,hη,H⟩ := exists_crossoverRankOneRegularSiteEdge_inverse (δ:=1) zero_lt_one
  let K := 2*K₀
  have hK₀ : 0<K₀ := zero_lt_one.trans_le hK
  have hK' : 0<K := by unfold K; positivity
  refine ⟨η,K,hη,hK',?_⟩
  intro l hl b y R ε hε hChart hR hSmall D D₀
  have hL : 1≤(l+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨_,hD₀,hI⟩ : ‖D₀-ginibreFlatAugmentedSiteEdge (l+1) 0‖≤C*η ∧
      IsUnit D₀.det ∧ ‖D₀⁻¹‖≤K₀ := by
    apply H l hl 0 (by norm_num) b y 1 hη.le le_rfl
    intro i
    exact ⟨(hChart i).1,(hChart i).2,by simpa using hη.le⟩
  have hS : K₀*ε≤1/2 := by
    have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0≤K) hL) hε
    unfold K at h hSmall
    linarith only [h,hSmall]
  obtain ⟨z,hDet,hZ⟩ := exists_crossoverRankOneRegularSiteEdge_radial_log_error 0 b y 1 R
    hK₀.le hε hS hR hD₀ hI
  change D.det=D₀.det*Complex.exp z at hDet
  have hz : ‖z‖≤K*(l+1:ℝ)*ε := by simpa only [K,Nat.cast_add,Nat.cast_one] using hZ
  have hD : IsUnit D.det := by
    rw [hDet]
    exact hD₀.mul (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _))
  refine ⟨hD,hD₀,?_⟩
  rw [hDet,mul_comm D₀.det, mul_div_cancel_right₀ _ hD₀.ne_zero]
  exact (Complex.norm_exp_sub_one_le (hz.trans hSmall)).trans
    ((mul_le_mul_of_nonneg_left hz (by norm_num)).trans_eq (by ring))

end NHBandPoisson
