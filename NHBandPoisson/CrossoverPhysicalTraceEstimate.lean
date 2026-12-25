module

public import NHBandPoisson.CrossoverPhysicalFlatTrace

/-! The trace lost by replacing the physical frozen inverse with its
diagonal zero mode is controlled by relative frames on bounded lags. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J×F) F ℂ
local notation "U" => ComplexUnitary F

theorem norm_ginibrePhysicalPinned_cut_tracePair_le
    (Q : V) (T D : M) (ε : ℝ) (u : J→U) (i j : J)
    (hT : T.trace=0) (hD : D.trace=0)
    {η ξ v : ℝ} (hη : 0≤η) (hξ : 0≤ξ) (hv : 0≤v) :
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    let K := (ginibreRingBlockRows Q j)⁻¹*ginibreRingBlockRows Q i
    let C := (∑ s,ginibreRingOrdinaryWeight i s • G s : M)
    let U₀ := (u j).valᴴ*(u i).val
    let X := ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    let E := (crossoverPhysicalGaugedResidual u X).submatrix e e
    ‖K.trace‖≤v → ‖U₀-1‖≤ξ →
    (∀ s,ginibreRingOrdinaryWeight i s≠0 → ‖C⁻¹*G s*K-1‖≤η) →
    let c := v*((k+1:ℝ)*|ε| * ‖D‖*ξ)+((k+1:ℝ)*‖T‖*η)*(k+1:ℝ)
    ‖(ginibreSiteEdgeBlock E (.inl i) (.inr j)).trace‖≤c ∧
      ‖(ginibreSiteEdgeBlock E (.inr j) (.inl i)).trace‖≤c := by
  intro G K C U₀ X e E hK hU hFrame c
  let A := ginibreRingCausalSpatialBlock X i j
  have hUpper : (ginibreSiteEdgeBlock E (.inl i) (.inr j)).trace=A.trace :=
    (trace_crossoverPhysicalGaugedResidual_blocks u X i j).2.2.1
  have hLower : (ginibreSiteEdgeBlock E (.inr j) (.inl i)).trace=
      -star (A*((1:M) ⊗ₖ U₀)).trace :=
    (trace_crossoverPhysicalGaugedResidual_blocks u X j i).2.2.2
  have hUnit (Y : U) : ‖Y.val.trace‖≤(k+1:ℝ) := by
    calc
      _ ≤ ∑ f : F, ‖Y.val f f‖ := norm_sum_le _ _
      _ ≤ ∑ _ : F,(1:ℝ) := Finset.sum_le_sum fun f _ ↦ norm_complexUnitary_entry_le_one Y f f
      _ = _ := by simp
  have hOne : ‖(1:M).trace‖=(k+1:ℝ) := by
    rw [Matrix.trace_one,Fintype.card_fin,Complex.norm_natCast,Nat.cast_succ]
  constructor
  · rw [hUpper,show A.trace=(A*((1:M) ⊗ₖ (1:M))).trace by rw [Matrix.one_kronecker_one,Matrix.mul_one]]
    have h := norm_trace_ginibreRingCausalSpatialBlock_physical_pinned_source_mul_le
      Q T D (1:M) ε i j hT hD hη hFrame
    rw [sub_self,norm_zero,mul_zero,mul_zero,zero_add,hOne] at h
    exact h.trans (le_add_of_nonneg_left (by positivity [hv,hξ]))
  · rw [hLower,norm_neg,norm_star]
    have h := norm_trace_ginibreRingCausalSpatialBlock_physical_pinned_source_mul_le
      Q T D U₀ ε i j hT hD hη hFrame
    have hY : U₀=((u j)⁻¹*(u i)).val := rfl
    change ‖(A*((1:M) ⊗ₖ U₀)).trace‖≤_ at h
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hK (mul_le_mul_of_nonneg_left hU (by positivity)) (by positivity) hv
    · exact mul_le_mul_of_nonneg_left (hY ▸ hUnit ((u j)⁻¹*(u i))) (by positivity)

set_option maxHeartbeats 3000000 in
theorem exists_norm_trace_crossoverPhysicalFlatResidual_le_of_cut_blocks
    {δ : ℝ} (hδ : 0<δ) :
    ∃ C r : ℝ, 0<C ∧ 0<r ∧ r<1 ∧
      ∀ {l : ℕ}, 3≤l+1 → ∀ (a : ℂ), δ≤1-‖a‖^2 →
      ∀ {k : ℕ} (u : Fin (l+1)→ComplexUnitary (Fin (k+1)))
        (X : Matrix (Fin (l+1)×(Fin (k+1)×Fin (k+1))) (Fin (l+1)×(Fin (k+1)×Fin (k+1))) ℂ)
        (m : ℕ) {B ε : ℝ}, 0≤B → 0≤ε →
      let e := ginibreRingAugmentedTensorEquiv l (k+1)
      let E := (crossoverPhysicalGaugedResidual u X).submatrix e e
      let b₁₂ (i j : Fin (l+1)) := ‖(ginibreSiteEdgeBlock E (.inl i) (.inr j)).trace‖
      let b₂₁ (i j : Fin (l+1)) := ‖(ginibreSiteEdgeBlock E (.inr i) (.inl j)).trace‖
      (∀ i j,b₁₂ i j≤B ∧ b₂₁ i j≤B) →
      (∀ i j,cyclicBlockDistance i j≤m → b₁₂ i j≤ε ∧ b₂₁ i j≤ε) →
      let G := crossoverRingUngaugeAugmented u (ginibreRingGaugedAugmentedFlat l (k+1) a)
      ‖(G⁻¹*ginibreResidualOffDiagonal X).trace‖ ≤ C*((l+1:ℝ)*ε+((l+1:ℝ)*B)*r^m) := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_norm_trace_ginibreFlatInverse_mul_blocks_le_of_lag_traces hδ
  refine ⟨C,r,hC,hr,hr₁,?_⟩
  intro l hL a ha k u X m B ε hB hε e E b₁₂ b₂₁ hAll hNear G
  rw [show (G⁻¹*ginibreResidualOffDiagonal X).trace=_
    from trace_crossoverPhysicalFlatResidual a u X]
  apply H hL a ha E m (by positivity) (by positivity)
  · intro s t d
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (l+1),B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases s <;> cases t <;> simp only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_true,ite_false]
        · rw [(trace_crossoverPhysicalGaugedResidual_blocks u X i (i+d)).2.1,norm_zero]
          exact hB
        · exact (hAll i (i+d)).2
        · exact (hAll i (i+d)).1
        · rw [(trace_crossoverPhysicalGaugedResidual_blocks u X i (i+d)).1,norm_zero]
          exact hB
      _ = _ := by simp
  · intro s t d hd
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (l+1),ε := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hLag : cyclicBlockDistance i (i+d)≤m := by
          rw [cyclicBlockDistance_comm d 0] at hd
          simpa only [cyclicBlockDistance,add_comm i d,add_sub_cancel_right,sub_zero] using hd
        cases s <;> cases t <;> simp only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_true,ite_false]
        · rw [(trace_crossoverPhysicalGaugedResidual_blocks u X i (i+d)).2.1,norm_zero]
          exact hε
        · exact (hNear i (i+d) hLag).2
        · exact (hNear i (i+d) hLag).1
        · rw [(trace_crossoverPhysicalGaugedResidual_blocks u X i (i+d)).1,norm_zero]
          exact hε
      _ = _ := by simp

end NHBandPoisson
