module

public import NHBandPoisson.GinibreFrameClosingRowWeights
public import NHBandPoisson.GinibreCayleyMeasurable

/-! All closing coordinates, prefix weights and row shifts are measurable in their data. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "J" => Fin (n+1)
local notation "V" => (Fin n → I → ℂ)

theorem ginibreFrameMatrixUnits_inv_val (u : Mˣ) : (u⁻¹ : Mˣ).val=u.val⁻¹ :=
  (Matrix.inv_eq_left_inv (by simp : (u⁻¹ : Mˣ).val*u.val=1)).symm

private theorem measurable_ginibreMatrixInverse : Measurable (fun A : M ↦ A⁻¹) :=
  ginibreMeasurable_matrix_inv_of_continuous continuous_id

theorem measurable_ginibreFrameOrderedMatrixProd {S : Type*} [MeasurableSpace S] {m : ℕ}
    {A : Fin m → S → M} (hA : ∀ i, Measurable (A i)) :
    Measurable (fun x ↦ (List.ofFn (fun i ↦ A i x)).prod) := by
  induction m with
  | zero => simp only [List.ofFn_zero,List.prod_nil]; exact measurable_const
  | succ m ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact ginibreMeasurable_matrix_mul (hA 0) (ih (fun i ↦ hA i.succ))

theorem measurable_ginibreFrameCoordinatesOfTriangular :
    Measurable (ginibreFrameCoordinatesOfTriangular (k:=k)) := by
  unfold ginibreFrameCoordinatesOfTriangular
  have hD : Measurable (fun A : M ↦ Matrix.diagonal (fun i ↦ A i i)) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact measurable_id.eval_matrix
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact measurable_const
  have hMul := ginibreMeasurable_matrix_mul hD measurable_ginibreMatrixInverse
  have hS : Measurable (fun A : M ↦ (1:M)-Matrix.diagonal (fun i ↦ A i i)*A⁻¹) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_const.sub hMul.eval_matrix
  have hP : Measurable (fun A : M ↦ fun i : I ↦ 2*Real.log (A i i).re) :=
    measurable_pi_iff.mpr fun i ↦ (Real.measurable_log.comp
      (Complex.continuous_re.measurable.comp (measurable_id.eval_matrix (i:=i) (j:=i)))).const_mul 2
  exact hP.prodMk (measurable_pi_iff.mpr fun p ↦ Complex.continuous_conj.measurable.comp hS.eval_matrix)

theorem measurable_ginibreFrameCloseCoordinates :
    Measurable (ginibreFrameCloseCoordinates (k:=k) (n:=n)) := by
  let H (x : Fin n → X) := ginibreFrameUnitPath n 1 x (Fin.last n)
  have hVal (x : Fin n → X) : (H x).val=(List.ofFn (fun i ↦ ginibreFrameTriangular (x i))).prod := by
    unfold H
    rw [ginibreFrameUnitPath_last_eq_ordered_product,one_mul]
    let U := Units.coeHom M
    change U (List.ofFn _).prod=_
    rw [map_list_prod,List.map_ofFn]
    rfl
  have hH : Measurable (fun x ↦ (H x).val) := by
    simp_rw [hVal]
    exact measurable_ginibreFrameOrderedMatrixProd (fun i ↦
      continuous_ginibreFrameTriangular_allRanks.measurable.comp (measurable_pi_apply i))
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · unfold ginibreFrameCloseCoordinates
    simp only [Fin.snoc_last,ginibreFrameMatrixUnits_inv_val]
    exact measurable_ginibreFrameCoordinatesOfTriangular.comp (measurable_ginibreMatrixInverse.comp hH)
  · unfold ginibreFrameCloseCoordinates
    simp only [Fin.snoc_castSucc]
    exact measurable_pi_apply j

theorem measurable_ginibreFrameClosingRowWeight (i : J) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → X) ↦ ginibreFrameClosingRowWeight p.1 p.2 i) := by
  let P := (Fin n → ℝ) × (Fin n → X)
  let B (p : P) (t : Fin i.val) :=
    ginibreFrameTriangularUnit (ginibreFramePrefix (ginibreFrameCloseCoordinates p.2) i t)
  let d (p : P) (t : Fin i.val) :=
    ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal p.1) i t
  have hd (t : Fin i.val) : Measurable (fun p : P ↦ d p t) := by
    let j : J := ⟨t.val,t.isLt.trans i.isLt⟩
    have h (j : J) : Measurable (fun a : Fin n → ℝ ↦ ginibreFrameClosingRowLogDiagonal a j) := by
      refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · simp only [ginibreFrameClosingRowLogDiagonal,Fin.snoc_last]
        exact (Finset.measurable_fun_sum _ fun l _ ↦ (measurable_pi_apply l).div_const _).neg
      · simp only [ginibreFrameClosingRowLogDiagonal,Fin.snoc_castSucc]
        exact (measurable_pi_apply l).div_const _
    exact (h j).comp measurable_fst
  have hB (t : Fin i.val) : Measurable (fun p : P ↦ (B p t).val) := by
    let j : J := ⟨t.val,t.isLt.trans i.isLt⟩
    exact continuous_ginibreFrameTriangular_allRanks.measurable.comp
      ((measurable_pi_apply j).comp (measurable_ginibreFrameCloseCoordinates.comp measurable_snd))
  have hP' : Measurable (fun p : P ↦ (List.ofFn (B p)).prod.val) := by
    have he (p : P) : (List.ofFn (B p)).prod.val=(List.ofFn (fun i ↦ (B p i).val)).prod := by
      let U := Units.coeHom M
      change U (List.ofFn (B p)).prod=_
      rw [map_list_prod U,List.map_ofFn]
      rfl
    simp_rw [he]
    exact measurable_ginibreFrameOrderedMatrixProd hB
  have hExp : Measurable (fun p : P ↦ (Real.exp (∑ t, d p t):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
      (Finset.measurable_fun_sum _ (fun t _ ↦ hd t)))
  have he (p : P) : ginibreFrameClosingRowWeight p.1 p.2 i =
      (Real.exp (∑ t, d p t):ℂ) • ((List.ofFn (B p)).prod.val)⁻¹ := by
    unfold ginibreFrameClosingRowWeight ginibreFrameRowPrefixWeight
    rw [ginibreFrameMatrixUnits_inv_val]
    rfl
  simp_rw [he]
  exact hExp.smul (measurable_ginibreMatrixInverse.comp hP')

private theorem measurable_complexVecMul {P : Type*} [MeasurableSpace P]
    {x : P → I → ℂ} {A : P → M} (hx : Measurable x) (hA : Measurable A) :
    Measurable (fun p ↦ x p ᵥ* A p) := by
  apply measurable_pi_iff.mpr
  intro j
  simp only [Matrix.vecMul,dotProduct]
  exact Finset.measurable_fun_sum _ fun b _ ↦
    ((measurable_pi_apply b).comp hx).mul (hA.eval_matrix (i:=b) (j:=j))

private theorem measurable_complexMatrix_sub {P : Type*} [MeasurableSpace P]
    {A B : P → M} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p ↦ A p-B p) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact hA.eval_matrix.sub hB.eval_matrix

theorem measurable_ginibreFrameFreeRowShift_joint :
    Measurable (fun p : (J → M) × V ↦ ginibreFrameFreeRowShift p.1 p.2) := by
  let P := (J → M) × V
  let A (p : P) := ginibreFrameRowWeightDifference p.1 p.2
  let B (p : P) := (∑ i, p.1 i)⁻¹
  have hZ (i : Fin n) : Measurable (fun p : P ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hE (i : J) : Measurable (fun p : P ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hA : Measurable A := by
    unfold A
    change Measurable (fun p : P ↦ ∑ i : Fin n, p.2 i ᵥ* (p.1 i.castSucc-p.1 (Fin.last n)))
    exact Finset.measurable_fun_sum _ fun i _ ↦
      measurable_complexVecMul (hZ i) (measurable_complexMatrix_sub (hE i.castSucc) (hE (Fin.last n)))
  have hSum : Measurable (fun p : P ↦ ∑ i, p.1 i) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun a _ ↦ (hE a).eval_matrix
  have hB : Measurable B := measurable_ginibreMatrixInverse.comp hSum
  have hSub (i : Fin n) : Measurable (fun p : P ↦ p.2 i-(A p ᵥ* B p)) :=
    (hZ i).sub (measurable_complexVecMul hA hB)
  have he (p : P) (i : Fin n) : ginibreFrameFreeRowShift p.1 p.2 i=p.2 i-(A p ᵥ* B p) := by
    unfold ginibreFrameFreeRowShift ginibreFrameRowConstantCorrection
    rfl
  exact measurable_pi_iff.mpr (fun i ↦ by simpa only [he] using hSub i)

theorem measurable_ginibreFrameClosingRowWeight_joint :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → X) ↦
      ginibreFrameClosingRowWeight p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_ginibreFrameClosingRowWeight i

theorem measurable_ginibreFrameClosingUpperRowShift :
    Measurable (fun p : (Fin n → ℝ) × ((Fin n → X) × V) ↦
      ginibreFrameClosingUpperRowShift p.1 p.2.1 p.2.2) := by
  let P := (Fin n → ℝ) × ((Fin n → X) × V)
  let Q := (Fin n → ℝ) × (Fin n → X)
  let read (p : P) : Q := (p.1,p.2.1)
  let e (p : Q) := ginibreFrameClosingRowWeight p.1 p.2
  let C := ginibreFrameConjugateRow (k:=k) (n:=n)
  let v (p : P) := p.2.2
  let mapIn (p : P) := (e (read p),C (v p))
  let shift (p : (J→M)×V) := ginibreFrameFreeRowShift p.1 p.2
  have hRead : Measurable read := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have he : Measurable e := measurable_ginibreFrameClosingRowWeight_joint
  have hC : Measurable C := (measurePreserving_ginibreRowConj (k:=k) (n:=n)).measurable
  have hv : Measurable v := measurable_snd.comp measurable_snd
  have hIn : Measurable mapIn := (he.comp hRead).prodMk (hC.comp hv)
  have hS : Measurable shift := measurable_ginibreFrameFreeRowShift_joint
  change Measurable (C ∘ (shift ∘ mapIn))
  exact hC.comp (hS.comp hIn)

end NHBandPoisson
