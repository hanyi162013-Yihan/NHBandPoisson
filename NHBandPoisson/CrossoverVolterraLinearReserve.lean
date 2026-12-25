module

public import NHBandPoisson.CrossoverRefinedVolterraStateBounds
public import NHBandPoisson.CrossoverResidualLinearReserve

/-! A short deterministic refinement and the cut recurrence bound the
compression by a Gaussian reserve and a term linear in the greedy count. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 3200000 in
theorem exists_norm_det_ginibreVolterraCompression_le_linear_reserve
    (f s v : ℕ) {C S B θ : ℝ} (hB : 0 ≤ B) (hθ : 0<θ) :
    ∃ b : ℕ, 0<b ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ}, b ≤ L →
      ∀ {F G J : Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
        [Fintype J] [DecidableEq J],
      Fintype.card F=v → Fintype.card G=f →
      ∀ (H : Fin L → Matrix F F ℂ) (p : GinibreLineInterval L → ℝ) (τ : ℝ)
        (D : Matrix (Fin L×F) (Fin L×F) ℂ),
      (∀ i, IsUnit (H i).det) →
      (∀ i, ((Finset.univ : Finset (Fin L×F)).filter (fun j ↦ D i j≠0)).card ≤ s) →
      (∀ t∈ginibreGreedyIntervalPartition p τ, ∀ {a c : Fin L},
        t.val.1.val ≤ a.val → a ≤ c → c.val ≤ t.val.2.val →
        ∀ i j, ‖ginibreVolterraSiteTransfer H c a i j‖ ≤ B) →
      let κ := Real.sqrt ((L:ℝ)*ginibreComplexFrobeniusSq D)
      ∀ (A : Matrix ((Fin L×F)⊕(Fin L×F)) ((Fin L×F)⊕(Fin L×F)) ℂ)
        (U : ComplexUnitary ((Fin L×F)⊕(Fin L×F))) (e : G⊕J≃(Fin L×F)⊕(Fin L×F)),
      IsUnit A.det → ‖A⁻¹‖ ≤ C →
      (∀ V : Matrix (Fin L×F) (Fin L×F) ℂ, (∀ i j, ‖V i j‖ ≤ B) →
        ‖(A⁻¹*ginibreResidualOffDiagonal (D*V)).trace‖ ≤ S*κ) →
      ∀ ω : ℂ, ‖((U.valᴴ*(A+ω • ginibreResidualOffDiagonal (D*ginibreCutVolterraMatrix H))*U.val).submatrix
        (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
        ‖A.det‖*Real.exp (K*(1+(ginibreGreedyIntervalCount p τ:ℝ))+θ*(‖ω‖*κ)^2) := by
  let d := (s:ℝ)*(v:ℝ)*B^2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (8*(1+C^2)*d/θ)
  have hb' : 0<(b:ℝ) := (by positivity : 0 ≤ 8*(1+C^2)*d/θ).trans_lt hb
  have hb₀ : 0<b := by exact_mod_cast hb'
  let B₀ := d+((v:ℝ)^2*B^2)*(1+(b:ℝ))
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  obtain ⟨K,hK,Hest⟩ :=
    exists_norm_det_ginibreResidualCompression_le_linear_reserve (C:=C) (T:=S) f hB₀ hθ
  refine ⟨b,hb₀,K,hK,?_⟩
  intro L hbL F G J _ _ _ _ _ _ hF hG H p τ D hH hD hLocal κ A U e hA hAInv hTrace ω
  let I := Fin L×F
  let m := L/b+1
  let s₀ := ginibreRefinedGreedySiteStart p τ m
  let V := ginibreResetVolterraMatrix H s₀ Fin.val
  let X := ginibreVolterraStateOutput H s₀
  let Y := ginibreVolterraStateInput H s₀
  let Q := ginibreVolterraStateStep H s₀
  let T₀ := ginibreVolterraStatePrefix H s₀
  let N := Real.sqrt (L:ℝ)
  let j := ginibreGreedyIntervalCount p τ
  have hm : 0 < m := Nat.succ_pos _
  have hCover : L ≤ b*m := by
    have h := (Nat.div_lt_iff_lt_mul hb₀).mp (Nat.lt_succ_self (L/b))
    simpa only [m,Nat.mul_comm b (L/b+1)] using h.le
  have hStart (i : Fin L) : s₀ i ≤ i := ginibreRefinedGreedySiteStart_le p τ m i
  have hStart' (i : Fin L) : s₀ (s₀ i)=s₀ i := ginibreRefinedGreedySiteStart_idem p τ hm i
  obtain ⟨hV,hVRow,hX,hY,hQ⟩ := ginibreRefinedVolterraStateBounds H p τ hm hB hLocal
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
  have hRF : ginibreComplexFrobeniusSq R₁ ≤ B₀ := by
    have hY' : ginibreRectangularEnergy Y ≤ (L:ℝ)*(v:ℝ)^2*B^2 := by
      change ginibreComplexFrobeniusSq Y ≤ _
      simpa only [hF] using hY
    change ginibreRectangularEnergy R₁ ≤ _
    rw [show R₁=((N⁻¹:ℝ):ℂ) • Y from rfl,ginibreRectangularEnergy_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le),inv_pow,
      show N^2=(L:ℝ) from Real.sq_sqrt hL.le]
    calc
      _ ≤ (L:ℝ)⁻¹*((L:ℝ)*(v:ℝ)^2*B^2) := mul_le_mul_of_nonneg_left hY' (inv_nonneg.mpr hL.le)
      _ = (v:ℝ)^2*B^2 := by rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
      _ ≤ _ := hB₂
  have hQF : ginibreComplexFrobeniusSq Q ≤ B₀*j := by
    have hn := card_ginibreRefinedGreedyActiveStarts_le p τ hm hCover
    calc
      _ ≤ ((Finset.univ.filter (ginibreVolterraActiveStart s₀)).card:ℝ)*(v:ℝ)^2*B^2 := by
        simpa only [hF] using hQ
      _ ≤ ((j:ℝ)*(b:ℝ))*(v:ℝ)^2*B^2 := by
        have hh : ((Finset.univ.filter (ginibreVolterraActiveStart s₀)).card:ℝ) ≤ (j:ℝ)*(b:ℝ) := by
          exact_mod_cast hn
        gcongr
      _ = ((v:ℝ)^2*B^2*b)*j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₃ (Nat.cast_nonneg _)
  rw [hDX]
  exact Hest hG A (D*V) L₁ R₁ Q S₁ U e j hκ hA hAInv
    (det_one_sub_ginibreVolterraStateStep H s₀ hStart) (trace_ginibreVolterraStateStep H s₀ hStart)
    hSX (hTrace V hV) hE hLF hRF hQF ω

end NHBandPoisson
