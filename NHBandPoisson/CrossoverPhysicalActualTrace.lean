module

public import NHBandPoisson.CrossoverPhysicalBaseBand

/-! On the physical chart, vanishing bounded-lag traces also give
vanishing ordinary trace for the unfrozen augmented inverse. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.Operator Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l]×P)
local notation "D[" l "]" => Matrix (I[l]) (I[l]) ℂ

set_option maxHeartbeats 3800000 in
theorem tendsto_trace_crossoverPhysicalActualResidual_of_lag_bounds
    (l : ℕ→ℕ) (a : ℕ→ℂ) {δ B E₀ : ℝ} (hδ : 0<δ) (hB : 0≤B) (hE₀ : 0≤E₀)
    (hL : ∀ n,3≤l n+1) (ha : ∀ n,δ≤1-‖a n‖^2)
    (g h R : ∀ n,J[l n]→M) (u : ∀ n,J[l n]→U) (X : ∀ n,D[l n]) :
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let Z n := crossoverPhysicalGaugedResidual (u n) (X n)
    let e n := ginibreRingAugmentedTensorEquiv (l n) (k+1)
    let E n := (Z n).submatrix (e n) (e n)
    let b₁₂ n (i j : J[l n]) := ‖(ginibreSiteEdgeBlock (E n) (.inl i) (.inr j)).trace‖
    let b₂₁ n (i j : J[l n]) := ‖(ginibreSiteEdgeBlock (E n) (.inr i) (.inl j)).trace‖
    (∀ᶠ n in atTop,IsUnit (G n).det) →
    (∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i j,‖(G n-A n) i j‖≤η n) →
    (∀ᶠ n in atTop,∀ i j,‖Z n i j‖≤E₀/(l n+1:ℝ)) →
    (∀ n i j,b₁₂ n i j≤B/(l n+1:ℝ) ∧ b₂₁ n i j≤B/(l n+1:ℝ)) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
      b₁₂ n i j≤η/(l n+1:ℝ) ∧ b₂₁ n i j≤η/(l n+1:ℝ)) →
    Tendsto (fun n ↦ ((G n)⁻¹*Z n).trace) atTop (𝓝 0) := by
  intro G A Z e E b₁₂ b₂₁ hG hSmall hEntry hAll hNear
  obtain ⟨η,hη,hη₀⟩ := hSmall
  obtain ⟨K,hK,hInv⟩ := exists_crossoverFlatInverse_linftyNorm_le hδ
  have hNorm : Tendsto (fun n ↦ ‖G n-A n‖) atTop (𝓝 0) :=
    tendsto_norm_crossoverPhysicalAugmented_sub_flat_of_uniform_entry l a g h R u η hη
      (hη₀.mono fun _ h ↦ h.1) (hη₀.mono fun _ h ↦ h.2)
  have hUnit : ∀ᶠ n in atTop,IsUnit (A n).det ∧ IsUnit (G n).det := hG.mono fun n hn ↦
    ⟨(isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat
      (l:=l n) (k:=k+1) (a n) hδ (ha n)).1,hn⟩
  let C := 2*((Fintype.card P:ℝ)*E₀)
  have hC : 0≤C := by unfold C; positivity
  have hZ : ∀ᶠ n in atTop,∀ i j,‖Z n i j‖≤C/(Fintype.card (I[l n]⊕I[l n]):ℝ) := by
    filter_upwards [hEntry] with n hn i j
    refine (hn i j).trans_eq ?_
    unfold C
    simp only [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,Fintype.card_fin,Nat.cast_one]
    rw [← two_mul]
    have hp : (Fintype.card P:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp <;> ring
  have hChange := tendsto_trace_crossover_inverse_replacement A G Z hK.le hC hUnit
    (Eventually.of_forall fun n ↦ hInv (hL n) (a n) (ha n)) hNorm hZ (fun _ ↦ inferInstance)
  have hFlat := tendsto_trace_crossoverPhysicalFlatResidual_of_lag_bounds l a hδ hB hL ha u X hAll hNear
  have hFlat' : Tendsto (fun n ↦ ((A n)⁻¹*Z n).trace) atTop (𝓝 0) := by
    refine hFlat.congr fun n ↦ ?_
    have ht := trace_crossoverPhysicalFlatResidual (a n) (u n) (X n)
    change _=(((ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:Matrix P P ℂ))⁻¹)*
      (Z n).submatrix (e n) (e n)).trace at ht
    rw [ht,← show (A n).submatrix (e n) (e n)=ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ
      (1:Matrix P P ℂ) from ginibreRingGaugedAugmented_flat (a n) (1:U),
      Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
  simpa only [sub_add_cancel,zero_add] using hChange.add hFlat'

end NHBandPoisson
