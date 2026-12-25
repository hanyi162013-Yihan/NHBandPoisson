module

public import NHBandPoisson.SchurFlagCostLowerBound
public import NHBandPoisson.SchurFlagRegressionEnergy

/-! A uniform polynomial bound on the Schur complementary determinant products. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal ComplexConjugate

namespace NHBandPoisson

private theorem norm_det_le_factorial_mul_pow_of_entry_bound {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : ℝ) (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (m.factorial : ℝ) * B^m := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ p : Equiv.Perm (Fin m), ‖((Equiv.Perm.sign p : ℤ) : ℂ) * ∏ i, A (p i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin m), B^m := by
      apply Finset.sum_le_sum
      intro p _
      have hp : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp <;> simp [hp]
      rw [norm_mul,hp,one_mul,norm_prod]
      calc
        _ ≤ ∏ _ : Fin m, B := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h (p i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

theorem trace_re_conjTranspose_mul_eq_sum_directionLengthSq {I J : Type*}
    [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    (Aᴴ*A).trace.re = ∑ i, directionLengthSq (A i) := by
  change Complex.reCLM (∑ j, ∑ i, star (A i j) * A i j) = _
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold directionLengthSq
  apply Finset.sum_congr rfl
  intro j _
  change (conj (A i j)*A i j).re = _
  rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

private theorem norm_sq_entry_le_trace {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (i : I) (j : J) :
    ‖A i j‖^2 ≤ (Aᴴ*A).trace.re := by
  classical
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  have hj : ‖A i j‖^2 ≤ directionLengthSq (A i) :=
    Finset.single_le_sum (f := fun l : J ↦ ‖A i l‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun l : I ↦ directionLengthSq (A l))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private theorem trace_re_conjTranspose_mul_unitarySimilarity {I : Type*} [Fintype I] [DecidableEq I]
    (U : ComplexUnitary I) (X : Matrix I I ℂ) :
    (((U.valᴴ * X * U.val)ᴴ) * (U.valᴴ * X * U.val)).trace.re = (Xᴴ*X).trace.re := by
  have hU := complexUnitary_conjTranspose_mul U
  have hU' : U.val * U.valᴴ = 1 := mul_eq_one_comm.mp hU
  have h : (U.valᴴ * X * U.val)ᴴ * (U.valᴴ * X * U.val) =
      U.valᴴ * (Xᴴ*X) * U.val := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    rw [show U.valᴴ * (Xᴴ * U.val) * (U.valᴴ * X * U.val) =
          (U.valᴴ * Xᴴ) * (U.val * U.valᴴ) * X * U.val by simp [Matrix.mul_assoc],
      hU',Matrix.mul_one,Matrix.mul_assoc _ Xᴴ X]
  rw [h,Matrix.trace_mul_cycle,hU',Matrix.one_mul]

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m

private theorem norm_sq_schurFlagSplitRowsMatrix_entry_le
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (x : SchurFlagSplitRows S q) (r s : R) :
    ‖schurFlagSplitRowsMatrix S q x r s‖^2 ≤ directionLengthSq (x r) := by
  classical
  let p : SchurFlagRows R k × SchurFlagFreeRows S q :=
    (fun r j ↦ x r (.inl j),fun r j ↦ x r (.inr j))
  have h : schurFlagSplitRowsMatrix S q x =
      assembleSchurFlagSupportedRows S (schurFlagJoinSupportedRows S q p) := by
    unfold schurFlagSplitRowsMatrix schurFlagSplitMatrix
    rw [LinearEquiv.symm_apply_apply,assembleSchurFlagSupportedRows_join]
  rw [h,assembleSchurFlagSupportedRows,Matrix.of_apply]
  by_cases hr : S r s
  · rw [dite_eq_left hr]
    let j := (schurFlagSupportedRowEquiv S q r).symm ⟨s,hr⟩
    have he : schurFlagJoinSupportedRows S q p r ⟨s,hr⟩ = x r j := by
      change Sum.elim (p.1 r) (p.2 r) j = x r j
      cases j <;> rfl
    rw [he]
    exact Finset.single_le_sum (f := fun l ↦ ‖x r l‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  · rw [dite_eq_right hr,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem trace_re_splitRowsMatrix_le_sum_directionLengthSq
    (S : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop) [DecidableRel S]
    (q : SchurFlagSupportedPivots (k := k) S) (x : SchurFlagSplitRows S q) :
    let X := schurFlagSplitRowsMatrix S q x
    (Xᴴ*X).trace.re ≤ (k+m : ℝ) * ∑ r, directionLengthSq (x r) := by
  intro X
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  unfold directionLengthSq
  calc
    _ ≤ ∑ _s : R, directionLengthSq (x r) := Finset.sum_le_sum fun s _ ↦
      norm_sq_schurFlagSplitRowsMatrix_entry_le S q x r s
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
      rfl

def schurFlagComplementMomentConstant (k m : ℕ) : ℝ :=
  ((m.factorial : ℝ)^2) ^ k * (2*((k+m:ℕ):ℝ)+2) ^ (k*m)

set_option maxHeartbeats 2400000 in
theorem schurFlagUnitaryComplementDetWeight_regressionAt_le
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (A : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    {β : ℝ} (hβ : schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A≤β)
    (hz : ∀ j,‖z j‖^2≤β)
    (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) :
    let S := schurFlagReindexedRingSupport d
    let V := schurFlagUnitaryColumns u
    let y := schurFlagIntrinsicRegressionMap S q (V,A) x
    schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q y) ≤
      ENNReal.ofReal (schurFlagComplementMomentConstant k m *
        (1+β+∑ r, directionLengthSq (x r))^(k*m)) := by
  intro S V y
  let α := schurFlagRingSchurCost d V A
  let X := schurFlagSplitRowsMatrix S q y
  let B := u.valᴴ * X * u.val
  let D := B.toBlocks₂₂
  let e := ∑ r, directionLengthSq (x r)
  let N : ℝ := (k+m:ℕ)
  let K := (2*N+2)*(1+β+e)
  have hOrth : Vᴴ*V = 1 := schurFlagUnitaryColumns_gram u
  have hA := trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW V A hOrth hV
  have hα : 0 ≤ α := by
    apply le_trans _ hA
    rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : 0 ≤ e := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hβ' : 0≤β := hα.trans hβ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : (Xᴴ*X).trace.re ≤ N*(e+α/3) := by
    have hb := trace_re_splitRowsMatrix_le_sum_directionLengthSq S q y
    change (Xᴴ*X).trace.re ≤ ((k:ℝ)+m) * ∑ r, directionLengthSq (y r) at hb
    have hN' : (k:ℝ)+m = N := (Nat.cast_add _ _).symm
    rw [hN'] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (sum_directionLengthSq_ringSchurRegression_le d q hW V A hV x) hN)
  have hD (i j : Fin m) : ‖D i j‖^2 ≤ N*(e+α/3) := by
    have hh := norm_sq_entry_le_trace B (Sum.inr i) (Sum.inr j)
    change ‖D i j‖^2 ≤ _ at hh
    rw [trace_re_conjTranspose_mul_unitarySimilarity u X] at hh
    exact hh.trans hE
  have hEntry (j : Fin k) (a b : Fin m) :
      ‖(D - z j • (1 : Matrix (Fin m) (Fin m) ℂ)) a b‖ ≤ Real.sqrt K := by
    have hI : ‖(z j • (1 : Matrix (Fin m) (Fin m) ℂ)) a b‖ ≤ ‖z j‖ := by
      by_cases hb : a = b <;> simp [hb]
    have hT : ‖(D - z j • (1 : Matrix (Fin m) (Fin m) ℂ)) a b‖ ≤ ‖D a b‖ + ‖z j‖ :=
      (norm_sub_le _ _).trans (add_le_add_right hI _)
    apply (Real.le_sqrt (norm_nonneg _) hK).mpr
    have hSum := pow_le_pow_left₀ (norm_nonneg _) hT 2
    have hh : (‖D a b‖ + ‖z j‖)^2 ≤ 2*(N*(e+α/3)+β) := by
      nlinarith only [sq_nonneg (‖D a b‖-‖z j‖),hD a b,hz j]
    refine hSum.trans (hh.trans ?_)
    dsimp only [K]
    nlinarith only [hα,hβ',he,hN,mul_nonneg hN hα,
      mul_nonneg hN (sub_nonneg.mpr (show α≤β from hβ))]
  unfold schurFlagUnitaryComplementDetWeight
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∏ _j : Fin k, (m.factorial : ℝ)^2 * K^m := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      intro j _
      have h := norm_det_le_factorial_mul_pow_of_entry_bound _ _ (hEntry j)
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow,pow_right_comm _ m 2,Real.sq_sqrt hK] at h'
      exact h'
    _ = _ := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,← pow_mul]
      unfold K schurFlagComplementMomentConstant N
      rw [mul_pow,mul_assoc,Nat.mul_comm m k,pow_mul]

theorem schurFlagUnitaryComplementDetWeight_regression_le
    (d : R ≃ Site W L) (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    (x : SchurFlagSplitRows (schurFlagReindexedRingSupport d) q) :
    let S := schurFlagReindexedRingSupport d
    let V := schurFlagUnitaryColumns u
    let A := schurFlagUpperOfSpectral z v
    let α := schurFlagRingSchurCost d V A
    let y := schurFlagIntrinsicRegressionMap S q (V,A) x
    schurFlagUnitaryComplementDetWeight u z (schurFlagSplitRowsMatrix S q y) ≤
      ENNReal.ofReal (schurFlagComplementMomentConstant k m *
        (1+α+∑ r, directionLengthSq (x r))^(k*m)) := by
  intro S V A α y
  have hCost := trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW V A
    (schurFlagUnitaryColumns_gram u) hV
  apply schurFlagUnitaryComplementDetWeight_regressionAt_le d q hW u A z hV le_rfl ?_ x
  intro j
  rw [← schurFlagUpperOfSpectral_diag z v j]
  exact (norm_sq_entry_le_trace A j j).trans hCost

end NHBandPoisson
