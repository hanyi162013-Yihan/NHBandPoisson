module

public import NHBandPoisson.GinibreRingAugmentedChartInverse
public import NHBandPoisson.GinibreRingInverseSummability

/-! The local inverse has uniform row and column sums, in the original
site-edge indexing as well as after reindexing by site. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

private theorem ginibre_shifted_half_decay_le {b : ℝ} (hb : 0<b) (hb₁ : b<1) (n : ℕ) :
    b^((n-1)/2)≤b⁻¹*(Real.sqrt b)^n := by
  let ρ := Real.sqrt b
  have hρ : 0<ρ := Real.sqrt_pos.mpr hb
  have hρ₁ : ρ≤1 := Real.sqrt_le_one.mpr hb₁.le
  have hSq : ρ^2=b := Real.sq_sqrt hb.le
  have hN : n≤2*((n-1)/2)+2 := by omega
  have he := pow_le_pow_of_le_one hρ.le hρ₁ hN
  rw [pow_add,pow_mul,hSq] at he
  have hMul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hb.le)
  calc
    _ = b⁻¹*(b^((n-1)/2)*b) := by
      rw [mul_comm (b^((n-1)/2)),← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
    _ ≤ _ := hMul

set_option maxHeartbeats 4500000 in
theorem exists_ginibreRingGaugedAugmented_inverse_sums_on_local_chart (k : ℕ) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d C ρ : ℝ, 0<d ∧ 0<C ∧ 0<ρ ∧ ρ<1 ∧ ∀ l : ℕ, ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R : Fin (l+1) → Matrix (Fin k) (Fin k) ℂ)
        (u : Fin (l+1) → ComplexUnitary (Fin k)),
      (∀ i, ‖g i-1‖≤d) → (∀ i, ‖h i-1‖≤d) →
      (∀ i, ‖R i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤d) →
      (∀ i j, cyclicBlockDistance i j≤1 → ‖ginibreRingRelativeUnitary u i j-1‖≤d) →
      let T := ginibreRingGaugedAugmented g h R u a
      IsUnit T.det ∧ ‖T‖≤4 ∧ ‖T⁻¹‖≤C ∧
      (∀ i j, ‖T⁻¹ i j‖≤C*ρ^(cyclicBlockDistance
        (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j))) ∧
      (∀ j, (∑ i, ‖T⁻¹ i j‖)≤C) ∧
      (∀ i, (∑ j, ‖T⁻¹ i j‖)≤C) := by
  obtain ⟨d,K,hd,hK,hInv⟩ := exists_ginibreRingGaugedAugmented_inverse_on_local_chart k hk hδ
  let b := 1-((4*(2*K))^2)⁻¹
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hb : 0<b := by
    unfold b
    have h' : (1:ℝ)<(4*(2*K))^2 := by nlinarith only [hK,sq_nonneg (K-1)]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h')
  have hb₁ : b<1 := sub_lt_self _ (by positivity)
  let ρ := Real.sqrt b
  have hρ : 0<ρ := Real.sqrt_pos.mpr hb
  have hρ₁ : ρ<1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hb.le hb₁
  let q := 4*(2*K)^2*b⁻¹
  have hq : 0<q := by unfold q; positivity
  let B := 2*(Fintype.card ((Fin k × Fin k) ⊕ (Fin k × Fin k)):ℝ)*q*(1-ρ)⁻¹
  have hB : 0≤B := by unfold B; positivity
  let C := 2*K+q+B
  have hC : 0<C := by unfold C; positivity
  refine ⟨d,C,ρ,hd,hC,hρ,hρ₁,?_⟩
  intro l a ha g h R u hg hh hR hU T
  obtain ⟨hDet,hT,hTInv,hEn⟩ := hInv l a ha g h R u hg hh hR hU
  let J := Fin (l+1)
  let V := Fin k × Fin k
  let f : J × (V ⊕ V) ≃ (J × V) ⊕ (J × V) := Equiv.prodSumDistrib _ _ _
  have hf (i : J × (V ⊕ V)) : ginibreRingAugmentedSite (f i)=i.1 := by
    rcases i with ⟨i,v|v⟩ <;> rfl
  have hGeom (i j : (J × V) ⊕ (J × V)) :
      ‖T⁻¹ i j‖≤q*ρ^(cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) := by
    let n := cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)
    have h := hEn i j
    change _≤b^((n-1)/2)*(4*(2*K)^2) at h
    refine h.trans ((mul_le_mul_of_nonneg_right (ginibre_shifted_half_decay_le hb hb₁ n)
      (by positivity)).trans_eq ?_)
    unfold q ρ
    ring
  have hRe (i j : J × (V ⊕ V)) : ‖(T⁻¹.submatrix f f) i j‖≤q*ρ^(cyclicBlockDistance i.1 j.1) := by
    simpa only [Matrix.submatrix_apply,hf] using hGeom (f i) (f j)
  obtain ⟨hCol,hRow⟩ := sum_norm_cyclicMatrix_of_geometric_le (T⁻¹.submatrix f f) hρ.le hρ₁ hq.le hRe
  have hB' : B≤C := by unfold C; linarith only [hK₀,hq]
  refine ⟨hDet,hT,hTInv.trans (by unfold C; linarith only [hq,hB]),?_,?_,?_⟩
  · intro i j
    exact (hGeom i j).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hK₀,hB]) (by positivity))
  · intro j
    have h := hCol (f.symm j)
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply] at h
    rw [Equiv.sum_comp f (fun i ↦ ‖T⁻¹ i j‖)] at h
    exact h.trans hB'
  · intro i
    have h := hRow (f.symm i)
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply] at h
    rw [Equiv.sum_comp f (fun j ↦ ‖T⁻¹ i j‖)] at h
    exact h.trans hB'

end NHBandPoisson
