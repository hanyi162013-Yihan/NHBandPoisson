module

public import NHBandPoisson.CrossoverVolterraResetEnergy
public import NHBandPoisson.CrossoverVolterraDefectRefinement
public import NHBandPoisson.CrossoverGreedyRefinedStarts
public import NHBandPoisson.CrossoverResidualScaledLinearReserve

/-! The reset recurrence retains a quadratic source reserve through
arbitrary transfers at prescribed positive defect cuts. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 3200000 in
theorem exists_norm_det_ginibreVolterraCompression_le_defect_linear_reserve
    (f s v : ℕ) {C S B θ : ℝ} (hB : 0 ≤ B) (hθ : 0<θ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ} [NeZero L], b ≤ L →
      ∀ {F G J : Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
        [Fintype J] [DecidableEq J],
      Fintype.card F=v → Fintype.card G=f →
      ∀ (H K₀ : Fin L → Matrix F F ℂ) (T : Finset (Fin L)) (p : GinibreLineInterval L → ℝ) (τ : ℝ)
        (D : Matrix (Fin L×F) (Fin L×F) ℂ),
      (∀ i, IsUnit (H i).det) → (∀ i, IsUnit (K₀ i).det) →
      (∀ q ∉ T, ginibreVolterraSiteTransfer H q (ginibrePreviousSite q) =
        ginibreVolterraSiteTransfer K₀ q (ginibrePreviousSite q)) →
      (∀ i, ((Finset.univ : Finset (Fin L×F)).filter (fun j ↦ D i j≠0)).card ≤ s) →
      (∀ t∈ginibreGreedyIntervalPartition p τ, ∀ {a c : Fin L},
        t.val.1.val ≤ a.val → a ≤ c → c.val ≤ t.val.2.val →
        ‖ginibreVolterraSiteTransfer K₀ c a‖ ≤ B) →
      let κ := Real.sqrt ((L:ℝ)*ginibreComplexFrobeniusSq D)
      ∀ (A : Matrix ((Fin L×F)⊕(Fin L×F)) ((Fin L×F)⊕(Fin L×F)) ℂ)
        (U : ComplexUnitary ((Fin L×F)⊕(Fin L×F))) (e : G⊕J≃(Fin L×F)⊕(Fin L×F)),
      IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ V : Matrix (Fin L×F) (Fin L×F) ℂ, (∀ i j, ‖V i j‖ ≤ B) →
        ‖(A⁻¹*ginibreResidualOffDiagonal (D*V)).trace‖ ≤ S*κ) →
      let u (i : Fin L×F) := crossoverVolterraDefectScale H T i.1
      let n := (Finset.univ.filter (fun i : Fin L×F => u i ≠ 1)).card
      ∀ ω : ℂ, (∏ i, u i)^2 * ‖((U.valᴴ*(A+ω • ginibreResidualOffDiagonal (D*ginibreCutVolterraMatrix H))*U.val).submatrix
        (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (K*(1+((ginibreGreedyIntervalCount p τ+T.card:ℕ):ℝ))+θ*(‖ω‖*κ)^2+n) := by
  let d := (s:ℝ)*(v:ℝ)*B^2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (8*(1+C^2)*d/θ)
  have hb' : 0<(b:ℝ) := (by positivity : 0 ≤ 8*(1+C^2)*d/θ).trans_lt hb
  have hb₀ : 0<b := by exact_mod_cast hb'
  let B₀ := d+((v:ℝ)^2*B^2)*(1+(b:ℝ))
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  obtain ⟨K,hK,Hest⟩ :=
    exists_norm_det_ginibreResidualCompression_le_scaled_linear_reserve (C:=C) (T:=S) f hB₀ hθ
  refine ⟨b,hb₀,K,hK,?_⟩
  intro L _ hbL F G J _ _ _ _ _ _ hF hG H K₀ T p τ D hH hK hEq hD hLocal κ A U e hA hAInv hTrace u n ω
  let I := Fin L×F
  let m := L/b+1
  let sbase := ginibreRefinedGreedySiteStart p τ m
  let s₀ := crossoverVolterraDefectRefinedStart T sbase
  let P := Matrix.diagonal (fun i : I => (u i:ℂ))
  let V := ginibreResetVolterraMatrix H s₀ Fin.val
  let X := ginibreVolterraStateOutput H s₀
  let Y := ginibreVolterraStateInput H s₀
  let Q := ginibreVolterraStateStep H s₀
  let T₀ := ginibreVolterraStatePrefix H s₀
  let N := Real.sqrt (L:ℝ)
  let j := ginibreGreedyIntervalCount p τ+T.card
  have hm : 0 < m := Nat.succ_pos _
  have hCover : L ≤ b*m := by
    have h := (Nat.div_lt_iff_lt_mul hb₀).mp (Nat.lt_succ_self (L/b))
    simpa only [m,Nat.mul_comm b (L/b+1)] using h.le
  have hs : ∀ i, sbase i ≤ i := ginibreRefinedGreedySiteStart_le p τ m
  have hStart : ∀ i, s₀ i ≤ i := crossoverVolterraDefectRefinedStart_le T sbase hs
  have hStart' : ∀ i, s₀ (s₀ i)=s₀ i :=
    crossoverVolterraDefectRefinedStart_idem T sbase hs (ginibreRefinedGreedySiteStart_idem p τ hm)
  have hGreedy (i : Fin L) : (ginibreGreedySiteStart p τ i).val ≤ (sbase i).val := le_max_left _ _
  let g := ginibreGreedySiteInterval p τ
  have hGEnd (i : Fin L) : i.val < (g i).val.val.2.val :=
    (Finset.mem_Ico.mp (mem_ginibreCutInterval.mp (ginibreGreedySiteInterval_mem p τ i))).2
  have hWithin (a b : Fin L) (ha : sbase b ≤ a) (hab : a ≤ b) :
      ‖ginibreVolterraSiteTransfer K₀ b a‖ ≤ B :=
    hLocal (g b).val (g b).property ((hGreedy b).trans ha) hab (hGEnd b).le
  have hAcross (q a : Fin L) (ha : sbase (ginibrePreviousSite q) ≤ a) (haq : a < q) :
      ‖ginibreVolterraSiteTransfer K₀ q a‖ ≤ B := by
    let b := ginibrePreviousSite q
    have hEnd := hGEnd b
    change q.val-1 < (g b).val.val.2.val at hEnd
    exact hLocal (g b).val (g b).property ((hGreedy b).trans ha) haq.le (by omega)
  obtain ⟨_,hX,hY,hQ⟩ := ginibreVolterraDefectRefinedStateEnergy_le
    H K₀ hH hK sbase T (ginibreRefinedGreedySiteStart_monotone p τ m) hs hB hEq hWithin hAcross
  have hWidth (a : Fin L) : a.val < (s₀ a).val+m :=
    (ginibreRefinedGreedySiteStart_width p τ hm a).trans_le
      (Nat.add_le_add_right (show (sbase a).val ≤ (s₀ a).val from le_max_left _ _) _)
  have hLocal₀ (a b : Fin L) (hb : s₀ a ≤ b) (hba : b ≤ a) (i j : F) :
      ‖ginibreVolterraSiteTransfer H a b i j‖ ≤ B := by
    have h := ginibreVolterraSiteTransfer_eq_of_adjacent_eq H K₀ hH hK hba (fun q hbq hqa =>
      hEq q (notMem_of_crossoverVolterraDefectRefinedStart_le hb hbq hqa))
    rw [h]
    exact (norm_ginibreVolterraSiteTransfer_entry_le _ _ _ _ _).trans
      (hWithin b a ((le_max_left _ _).trans hb) hba)
  obtain ⟨hV,hVRow⟩ := ginibreResetVolterraMatrix_energy_le_of_start_width H s₀ hB hWidth hLocal₀
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ₂ : κ^2=(L:ℝ)*ginibreComplexFrobeniusSq D :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (ginibreComplexFrobeniusSq_nonneg D))
  have hL : (0:ℝ)<L := by exact_mod_cast hb₀.trans_le hbL
  have hN : 0<N := Real.sqrt_pos.mpr hL
  have hmL : (m:ℝ) ≤ (2/b)*(L:ℝ) := by
    have hReal : ((L/b:ℕ):ℝ)*(b:ℝ) ≤ L := by exact_mod_cast Nat.div_mul_le_self L b
    have hbL' : (b:ℝ) ≤ L := by exact_mod_cast hbL
    simp only [m,Nat.cast_add,Nat.cast_one]
    rw [div_mul_eq_mul_div,le_div_iff₀ hb']
    nlinarith only [hReal,hbL']
  let L₁ := (N:ℂ) • (D*X)
  let R₁ := ((N⁻¹:ℝ):ℂ) • Y
  let S₁ := ((N⁻¹:ℝ):ℂ) • T₀
  have hSX : (1-Q)*S₁=R₁ := by
    simp only [S₁,R₁,Matrix.mul_smul]
    exact congrArg (((N⁻¹:ℝ):ℂ) • ·) (ginibreVolterraStateStep_mul_prefix H hH s₀ hStart hStart')
  have hDX : D*ginibreCutVolterraMatrix H=D*V+L₁*S₁ := by
    have h := ginibreVolterraCut_sub_reset_eq_state H hH s₀ hStart hStart'
    have hh : (ginibreCutVolterraMatrix H)=V+X*T₀ := by
      change ginibreCutVolterraMatrix H-V=X*T₀ at h
      exact eq_add_of_sub_eq' h
    have hN' : ((N⁻¹:ℝ):ℂ)*(N:ℂ)=1 := by
      rw [← Complex.ofReal_mul,inv_mul_cancel₀ hN.ne',Complex.ofReal_one]
    rw [hh,Matrix.mul_add]
    simp only [L₁,S₁,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hN',one_smul,Matrix.mul_assoc]
  have hE : ginibreComplexFrobeniusSq (D*V) ≤ θ/(4*(1+C^2))*κ^2 := by
    have hV' (a : I) : ∑ q, ‖V a q‖^2 ≤ ((2/b)*(L:ℝ))*(v:ℝ)*B^2 := by
      refine (hVRow a).trans ?_
      rw [hF]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmL (Nat.cast_nonneg _)) (sq_nonneg _)
    have hc : (2/b)*d ≤ θ/(4*(1+C^2)) := by
      have hh := (div_lt_iff₀ hθ).mp hb
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hb' (by positivity : 0<4*(1+C^2))]
      linarith only [hh]
    calc
      _ ≤ (s:ℝ)*(((2/b)*(L:ℝ))*(v:ℝ)*B^2)*ginibreComplexFrobeniusSq D :=
        ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D V s hD hV'
      _ = ((2/b)*d)*κ^2 := by rw [hκ₂]; dsimp only [d]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hB₁ : d ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have hB₂ : (v:ℝ)^2*B^2 ≤ B₀ := by
    refine (le_mul_of_one_le_right (mul_nonneg (sq_nonneg (v:ℝ)) (sq_nonneg B))
      (le_add_of_nonneg_right (Nat.cast_nonneg b))).trans ?_
    exact le_add_of_nonneg_left hd
  have hB₃ : (v:ℝ)^2*B^2*b ≤ B₀ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity : 0 ≤ (v:ℝ)^2*B^2)).trans ?_
    exact le_add_of_nonneg_left hd
  have hLF : ginibreComplexFrobeniusSq L₁ ≤ B₀*κ^2 := by
    have hX' (a : I) : ∑ q, ‖X a q‖^2 ≤ (v:ℝ)*B^2 := by simpa only [hF] using hX a
    change ginibreRectangularEnergy L₁ ≤ _
    rw [show L₁=(N:ℂ) • (D*X) from rfl,ginibreRectangularEnergy_smul,Complex.norm_real,
      Real.norm_of_nonneg hN.le,show N^2=(L:ℝ) from Real.sq_sqrt hL.le]
    calc
      _ ≤ (L:ℝ)*((s:ℝ)*((v:ℝ)*B^2)*ginibreComplexFrobeniusSq D) :=
        mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_sparse_mul_le_of_row_energy D X s hD hX') hL.le
      _ = d*κ^2 := by rw [hκ₂]; dsimp only [d]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₁ (sq_nonneg _)
  have hRF : ginibreComplexFrobeniusSq (P*R₁) ≤ B₀ := by
    have hY' : ginibreRectangularEnergy (P*Y) ≤ (L:ℝ)*(v:ℝ)^2*B^2 := by
      change ginibreComplexFrobeniusSq (P*Y) ≤ _
      simpa only [hF] using hY
    change ginibreRectangularEnergy (P*R₁) ≤ _
    rw [show R₁=((N⁻¹:ℝ):ℂ) • Y from rfl,Matrix.mul_smul,ginibreRectangularEnergy_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le),inv_pow,
      show N^2=(L:ℝ) from Real.sq_sqrt hL.le]
    calc
      _ ≤ (L:ℝ)⁻¹*((L:ℝ)*(v:ℝ)^2*B^2) := mul_le_mul_of_nonneg_left hY' (inv_nonneg.mpr hL.le)
      _ = (v:ℝ)^2*B^2 := by rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
      _ ≤ _ := hB₂
  have hQF : ginibreComplexFrobeniusSq (P*Q) ≤ B₀*j := by
    have hn := card_ginibreRefinedGreedyActiveStarts_le p τ hm hCover
    have hCount : (Finset.univ.filter (ginibreVolterraActiveStart sbase)).card + T.card ≤ j*b := by
      unfold j
      rw [Nat.add_mul]
      exact Nat.add_le_add hn (Nat.le_mul_of_pos_right T.card hb₀)
    calc
      _ ≤ (((Finset.univ.filter (ginibreVolterraActiveStart sbase)).card+T.card:ℕ):ℝ)*(v:ℝ)^2*B^2 := by
        simpa only [hF] using hQ
      _ ≤ ((j:ℝ)*(b:ℝ))*(v:ℝ)^2*B^2 := by
        have hh : (((Finset.univ.filter (ginibreVolterraActiveStart sbase)).card+T.card:ℕ):ℝ) ≤ (j:ℝ)*(b:ℝ) := by
          exact_mod_cast hCount
        gcongr
      _ = ((v:ℝ)^2*B^2*b)*j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₃ (Nat.cast_nonneg _)
  rw [hDX]
  exact Hest hG A (D*V) L₁ R₁ Q S₁ U e j u (fun i => crossoverVolterraDefectScale_pos_le_one H T i.1)
    hκ hA hAInv (det_one_sub_ginibreVolterraStateStep H s₀ hStart)
    (fun _ => ginibreVolterraStateStep_zero H s₀ hStart le_rfl)
    hSX (hTrace V hV) hE hLF hRF hQF ω

end NHBandPoisson
