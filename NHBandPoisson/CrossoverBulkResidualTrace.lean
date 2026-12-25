module

public import NHBandPoisson.CrossoverPhysicalBaseLimit

/-! The bounded cyclic lags need only have small traces away from the
cut. The exceptional rows have vanishing total microscopic weight. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.Operator Kronecker Fin.CommRing

namespace NHBandPoisson

private theorem norm_sum_crossoverResidualTraces_le {l m : ℕ}
    (f : Fin (l+1)→ℂ) {B η : ℝ} (hB : 0≤B) (hη : 0≤η)
    (hAll : ∀ i,‖f i‖≤B/(l+1:ℝ))
    (hNear : ∀ i∉cyclicBlockBall (0:Fin (l+1)) m,‖f i‖≤η/(l+1:ℝ)) :
    ‖∑ i,f i‖≤η+(2*(m:ℝ)+1)*(B/(l+1:ℝ)) := by
  let H := cyclicBlockBall (0:Fin (l+1)) m
  let J := (↑H:Set (Fin (l+1))).indicator (fun _ ↦ B/(l+1:ℝ))
  have hPt (i : Fin (l+1)) : ‖f i‖≤η/(l+1:ℝ)+J i := by
    by_cases hi : i∈H
    · rw [show J i=B/(l+1:ℝ) from Set.indicator_of_mem hi _]
      exact (hAll i).trans (le_add_of_nonneg_left (by positivity))
    · rw [show J i=0 from Set.indicator_of_notMem hi _,add_zero]
      exact hNear i hi
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hPt i).trans ?_)
  rw [Finset.sum_add_distrib]
  have hJ : (∑ i,J i)≤(2*(m:ℝ)+1)*(B/(l+1:ℝ)) := by
    unfold J
    rw [Finset.sum_indicator_subset _ (Finset.subset_univ H),Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cyclicBlockBall_le (0:Fin (l+1)) m) (by positivity)
  have hη' : (∑ _ : Fin (l+1),η/(l+1:ℝ))=η := by simp; field_simp
  rw [hη']
  exact add_le_add_right hJ _

set_option maxHeartbeats 4500000 in
theorem tendsto_trace_crossoverFlatResidual_of_lag_bounds_away_from_cut
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    {F : Type*} [Fintype F] [DecidableEq F] {δ B : ℝ} (hδ : 0<δ) (hB : 0≤B)
    (hL : ∀ᶠ n in atTop,3≤l n+1) (ha : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (E : ∀ n,Matrix ((Fin (l n+1)⊕Fin (l n+1))×F) ((Fin (l n+1)⊕Fin (l n+1))×F) ℂ) :
    let f n (s t : Bool) (i j : Fin (l n+1)) :=
      (ginibreSiteEdgeBlock (E n) (ginibreSiteEdgeLabel s i) (ginibreSiteEdgeLabel t j)).trace
    (∀ᶠ n in atTop,∀ s t i j,‖f n s t i j‖≤B/(l n+1:ℝ)) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ s t (i j : Fin (l n+1)),i∉cyclicBlockBall 0 m →
      cyclicBlockDistance i j≤m → ‖f n s t i j‖≤η/(l n+1:ℝ)) →
    Tendsto (fun n ↦ (((ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:Matrix F F ℂ))⁻¹)*E n).trace)
      atTop (𝓝 0) := by
  intro f hAll hNear
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_norm_trace_ginibreFlatInverse_mul_blocks_le_of_lag_traces hδ
  have hDecay : Tendsto (fun m : ℕ ↦ C*(B*r^m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul B).const_mul C)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨m,hm⟩ := (hDecay.eventually_lt_const (half_pos hε)).exists
  let η := ε/(4*C)
  have hη : 0<η := by unfold η; positivity
  have hInv : Tendsto (fun n ↦ (l n+1:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hl))
  have hCut := hInv.const_mul ((2*(m:ℝ)+1)*B)
  rw [mul_zero] at hCut
  have hCut' := hCut.eventually_lt_const hη
  filter_upwards [hL,ha,hAll,hNear m η hη,hCut'] with n hln han hb hnear hc
  have hsum (s t : Bool) (d : Fin (l n+1)) : ‖∑ i,f n s t i (i+d)‖≤B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hb s t i (i+d)).trans_eq ?_)
    simp
    field_simp
  have hsmall (s t : Bool) (d : Fin (l n+1)) (hd : cyclicBlockDistance d 0≤m) :
      ‖∑ i,f n s t i (i+d)‖≤2*η := by
    refine (norm_sum_crossoverResidualTraces_le (m:=m) _ hB hη.le (fun i ↦ hb s t i (i+d)) (fun i hi ↦ ?_)).trans ?_
    · have hLag : cyclicBlockDistance i (i+d)≤m := by
        rw [cyclicBlockDistance_comm d 0] at hd
        simpa only [cyclicBlockDistance,add_comm i d,add_sub_cancel_right,sub_zero] using hd
      exact hnear s t i (i+d) hi hLag
    · rw [div_eq_mul_inv,← mul_assoc]
      linarith
  have h := H hln (a n) han (E n) m hB (show 0≤2*η by positivity) hsum hsmall
  rw [dist_zero_right]
  refine h.trans_lt ?_
  have he : C*(2*η)=ε/2 := by
    unfold η
    field_simp [hC.ne']
    norm_num
  rw [mul_add,he]
  linarith

set_option maxHeartbeats 5000000 in
theorem tendsto_trace_crossoverPhysicalActualResidual_away_from_cut
    {k : ℕ} (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    {δ B E₀ : ℝ} (hδ : 0<δ) (hB : 0≤B) (hE₀ : 0≤E₀)
    (hL : ∀ᶠ n in atTop,3≤l n+1) (ha : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (g h R : ∀ n,Fin (l n+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (u : ∀ n,Fin (l n+1)→ComplexUnitary (Fin (k+1)))
    (X : ∀ n,Matrix (Fin (l n+1)×(Fin (k+1)×Fin (k+1))) (Fin (l n+1)×(Fin (k+1)×Fin (k+1))) ℂ) :
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let Z n := crossoverPhysicalGaugedResidual (u n) (X n)
    let e n := ginibreRingAugmentedTensorEquiv (l n) (k+1)
    let E n := (Z n).submatrix (e n) (e n)
    let b₁₂ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inl i) (.inr j)).trace‖
    let b₂₁ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inr i) (.inl j)).trace‖
    (∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i j,‖(G n-A n) i j‖≤η n) →
    (∀ᶠ n in atTop,∀ i j,‖Z n i j‖≤E₀/(l n+1:ℝ)) →
    (∀ᶠ n in atTop,∀ i j,b₁₂ n i j≤B/(l n+1:ℝ) ∧ b₂₁ n i j≤B/(l n+1:ℝ)) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,i∉cyclicBlockBall 0 m → cyclicBlockDistance i j≤m →
      b₁₂ n i j≤η/(l n+1:ℝ) ∧ b₂₁ n i j≤η/(l n+1:ℝ)) →
    Tendsto (fun n ↦ ((G n)⁻¹*Z n).trace) atTop (𝓝 0) := by
  intro G A Z e E b₁₂ b₂₁ hSmall hEntry hAll hNear
  obtain ⟨η,hη,hη₀⟩ := hSmall
  obtain ⟨ε,K,hε,_,hInvert⟩ := exists_ginibreRingGaugedAugmented_inverse_of_entry_near (k+1) (by omega) hδ
  have hG : ∀ᶠ n in atTop,IsUnit (G n).det := by
    filter_upwards [ha,hη₀,hη.eventually_le_const hε] with n hn hs he
    exact (hInvert (l n) (a n) hn (g n) (h n) (R n) (u n) (fun i j ↦ (hs.2 i j).trans he)).1
  obtain ⟨K',hK',hInv⟩ := exists_crossoverFlatInverse_linftyNorm_le hδ
  have hNorm : Tendsto (fun n ↦ ‖G n-A n‖) atTop (𝓝 0) :=
    tendsto_norm_crossoverPhysicalAugmented_sub_flat_of_uniform_entry l a g h R u η hη
      (hη₀.mono fun _ h ↦ h.1) (hη₀.mono fun _ h ↦ h.2)
  have hUnit : ∀ᶠ n in atTop,IsUnit (A n).det ∧ IsUnit (G n).det := by
    filter_upwards [hG,ha] with n hg hn
    exact ⟨(isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat
      (l:=l n) (k:=k+1) (a n) hδ hn).1,hg⟩
  let P := Fin (k+1)×Fin (k+1)
  let I n := Fin (l n+1)×P
  let C := 2*((Fintype.card P:ℝ)*E₀)
  have hZ : ∀ᶠ n in atTop,∀ i j,‖Z n i j‖≤C/(Fintype.card (I n⊕I n):ℝ) := by
    filter_upwards [hEntry] with n hn i j
    refine (hn i j).trans_eq ?_
    unfold C I
    simp only [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,Fintype.card_fin,Nat.cast_one]
    rw [← two_mul]
    have hp : (Fintype.card P:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  have hChange := tendsto_trace_crossover_inverse_replacement A G Z hK'.le (show 0≤C by unfold C; positivity) hUnit
    (by filter_upwards [hL,ha] with n hn hn' using hInv hn (a n) hn') hNorm hZ (fun _ ↦ inferInstance)
  have hFlat : Tendsto (fun n ↦ ((A n)⁻¹*Z n).trace) atTop (𝓝 0) := by
    refine (tendsto_trace_crossoverFlatResidual_of_lag_bounds_away_from_cut l hl a hδ hB hL ha E ?_ ?_).congr ?_
    · filter_upwards [hAll] with n hn s t i j
      cases s <;> cases t <;> simp only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_true,ite_false]
      · rw [(trace_crossoverPhysicalGaugedResidual_blocks (u n) (X n) i j).2.1,norm_zero]
        positivity
      · exact (hn i j).2
      · exact (hn i j).1
      · rw [(trace_crossoverPhysicalGaugedResidual_blocks (u n) (X n) i j).1,norm_zero]
        positivity
    · intro m η hη
      filter_upwards [hNear m η hη] with n hn s t i j hi hj
      cases s <;> cases t <;> simp only [ginibreSiteEdgeLabel,Bool.false_eq_true,ite_true,ite_false]
      · rw [(trace_crossoverPhysicalGaugedResidual_blocks (u n) (X n) i j).2.1,norm_zero]
        positivity
      · exact (hn i j hi hj).2
      · exact (hn i j hi hj).1
      · rw [(trace_crossoverPhysicalGaugedResidual_blocks (u n) (X n) i j).1,norm_zero]
        positivity
    · intro n
      change (((ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:Matrix P P ℂ))⁻¹)*
        (Z n).submatrix (e n) (e n)).trace=_
      rw [← show (A n).submatrix (e n) (e n)=ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ
        (1:Matrix P P ℂ) from ginibreRingGaugedAugmented_flat (a n) (1:ComplexUnitary (Fin (k+1))),
        Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
  simpa only [sub_add_cancel,zero_add] using hChange.add hFlat

end NHBandPoisson
