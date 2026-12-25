module

public import NHBandPoisson.GinibreIntervalTransferData
public import NHBandPoisson.GinibreFrameConditionalRowIntegral
public import NHBandPoisson.GinibreFrameClosingMeasurable
public import NHBandPoisson.BoxResolventMoments

/-! Transfer on a cut interval for the actual closed triangular field. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)
local notation "T" => GinibreLineInterval (n+1)

def ginibreFrameClosedIntervalTransferLog (x : Fin n → X) (s : T) : ℝ :=
  ginibreFrameIntervalTransferLog
    (fun j ↦ ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)) s

def ginibreFrameClosedDisjointTransferLog (j : ℕ) (x : Fin n → X) : ℝ :=
  ginibreDisjointIntervalSumMaximum j (ginibreFrameClosedIntervalTransferLog x)

theorem ginibreFrameClosedDisjointTransferLog_nonneg (j : ℕ) (x : Fin n → X) :
    0≤ginibreFrameClosedDisjointTransferLog j x := by
  simpa only [ginibreFrameClosedDisjointTransferLog,Finset.sum_empty] using sum_le_ginibreDisjointIntervalSumMaximum
    (ginibreFrameClosedIntervalTransferLog x) ∅ (j:=j)
    (mem_ginibreDisjointLineIntervalFamilies.mpr ⟨by simp,by simp⟩)

theorem measurable_ginibreFrameClosedIntervalTransferLog (s : T) :
    Measurable (fun x : Fin n → X ↦ ginibreFrameClosedIntervalTransferLog x s) := by
  let g (x : Fin n → X) (i : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
  let P (x : Fin n → X) := (ginibreLineIntervalProduct (g x) s).val
  have hP : Measurable P := by
    have h (x : Fin n → X) : P x=(List.ofFn
        (ginibreIntervalSlice (fun j ↦ ginibreFrameTriangular (ginibreFrameCloseCoordinates x j))
          s.val.1.val s.val.2.val (Nat.le_of_lt_succ s.val.2.isLt))).prod := by
      let Q := Units.coeHom (Matrix I I ℂ)
      change Q (List.ofFn _).prod=_
      rw [map_list_prod,List.map_ofFn]
      rfl
    change Measurable (fun x ↦ P x)
    simp_rw [h]
    apply measurable_ginibreFrameOrderedMatrixProd
    intro i
    let a := ginibreIntervalSite (Nat.le_of_lt_succ s.val.2.isLt) i
    exact continuous_ginibreFrameTriangular_allRanks.measurable.comp
      ((measurable_pi_apply a).comp measurable_ginibreFrameCloseCoordinates)
  have hNorm : Measurable (fun A : Matrix I I ℂ ↦ ‖A‖) := by
    apply measurable_of_Iio
    intro c
    change MeasurableSet {A : Matrix I I ℂ | ‖A‖<c}
    by_cases hc : 0<c
    · have h : {A : Matrix I I ℂ | ‖A‖<c} = ⋂ i : I, ⋂ j : I, {A | ‖A i j‖<c} := by
        ext A
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,Matrix.norm_lt_iff hc]
      rw [h]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_lt (((measurable_pi_apply j).comp (measurable_pi_apply i)).norm) measurable_const
    · have h : {A : Matrix I I ℂ | ‖A‖<c}=∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr (fun A h ↦ hc ((norm_nonneg A).trans_lt h))
      rw [h]
      exact MeasurableSet.empty
  change Measurable (fun x ↦ Real.log (max 1 (max ‖P x‖ ‖(P x)⁻¹‖)))
  exact Real.measurable_log.comp (measurable_const.max
    ((hNorm.comp hP).max (hNorm.comp (measurable_complexMatrixInverse.comp hP))))

theorem measurable_ginibreFrameClosedDisjointTransferLog (j : ℕ) :
    Measurable (ginibreFrameClosedDisjointTransferLog (n:=n) (k:=k) j) := by
  let ss := ginibreDisjointLineIntervalFamilies (n+1) j
  let f (s : Finset T) (x : Fin n → X) := ∑ i∈s, ginibreFrameClosedIntervalTransferLog x i
  have hf (s : Finset T) : Measurable (f s) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_ginibreFrameClosedIntervalTransferLog i)
  change Measurable (fun x ↦ ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) (fun s ↦ f s x))
  rw [show (fun x ↦ ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) (fun s ↦ f s x)) =
      ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) f by
    funext x
    exact (Finset.sup'_apply (ginibreDisjointLineIntervalFamilies_nonempty _ _) f x).symm]
  exact Finset.measurable_sup' _ (fun s _ ↦ hf s)

private theorem norm_ginibreMatrix_submatrix_equiv {F G : Type*} [Fintype F] [Fintype G]
    (e : F ≃ G) (A : Matrix G G ℂ) : ‖A.submatrix e e‖=‖A‖ := by
  apply le_antisymm
  · exact (Matrix.norm_le_iff (norm_nonneg _)).2
      (fun _ _ ↦ Matrix.norm_entry_le_entrywise_sup_norm A)
  · apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro a b
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using
      (Matrix.norm_entry_le_entrywise_sup_norm (A.submatrix e e) (i:=e.symm a) (j:=e.symm b))

theorem ginibreMatrixTransferSize_reindexUnit {F G : Type*} [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] (e : F ≃ G) (A : (Matrix G G ℂ)ˣ) :
    ginibreMatrixTransferSize (Units.map (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom A).val =
      ginibreMatrixTransferSize A.val := by
  let R := (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom
  have hInv : (R A.val)⁻¹=R (A⁻¹ : (Matrix G G ℂ)ˣ).val := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul]
    simp only [Units.inv_mul,map_one]
  have hA : A.val⁻¹=(A⁻¹ : (Matrix G G ℂ)ˣ).val :=
    Matrix.inv_eq_left_inv (by simp)
  change max 1 (max ‖R A.val‖ ‖(R A.val)⁻¹‖)=max 1 (max ‖A.val‖ ‖A.val⁻¹‖)
  rw [hInv,hA]
  change max 1 (max ‖A.val.submatrix e e‖ ‖(A⁻¹).val.submatrix e e‖)=_
  rw [norm_ginibreMatrix_submatrix_equiv,norm_ginibreMatrix_submatrix_equiv]

theorem ginibreFrameClosedTriangular_reindex (a : Fin n → ℝ) (x : Fin n → X)
    (w : Fin n → I → ℂ) (i : J) :
    let e : (I⊕Fin 1) ≃ Fin (k+1) := finSumFinEquiv
    let B := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
    let d := ginibreFrameClosingRowLogDiagonal a i
    let η := fun j : I ↦ star (ginibreFrameClosedShearRow a x w (i,j))
    (Units.map (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom
      (ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) i))).val =
        ginibreFrameRow B d η := by
  intro e B d η
  obtain ⟨z,rfl⟩ := surjective_ginibreFrameClosingUpperRowShift a x w
  have hClose : ginibreFrameExtendClosedRow a x z =
      ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a (ginibreFrameClosingUpperRowShift a x z)) :=
    ginibreFrameExtendClosedRow_eq_close a x z
  let E := ginibreFrameClosingRowWeight a x
  let u : J → I → ℂ := Fin.snoc (α:=fun _ ↦ I → ℂ) (fun i ↦ star (z i)) (-∑ i, star (z i))
  let c := ginibreFrameRowMeanShift E u
  have hη : (fun j : I ↦ star (ginibreFrameClosedShearRow a x
      (ginibreFrameClosingUpperRowShift a x z) (i,j))) = u i+c := by
    unfold ginibreFrameClosedShearRow
    rw [← hClose]
    change (fun j ↦ star (((hermitianLastCoordinateSplitEquiv k)
      ((hermitianLastCoordinateSplitEquiv k).symm
        (2*d,(star (u i+c),ginibreFrameCloseCoordinates x i)))).2.1 j))=_
    rw [(hermitianLastCoordinateSplitEquiv k).apply_symm_apply]
    change star (star (u i+c))=_
    exact star_star _
  change (ginibreFrameTriangular
    (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a (ginibreFrameClosingUpperRowShift a x z)) i)).submatrix e e =
      ginibreFrameRow B d
        (fun j ↦ star (ginibreFrameClosedShearRow a x (ginibreFrameClosingUpperRowShift a x z) (i,j)))
  rw [← hClose,hη]
  have h := ginibreFrameTriangular_splitLast (2*d) (star (u i+c)) (ginibreFrameCloseCoordinates x i)
  change (ginibreFrameTriangular (ginibreFrameExtendClosedRow a x z i)).submatrix e e=_ at h
  rw [h]
  unfold ginibreFrameRow
  simp only [B,ginibreFrameTriangularUnit_val,star_star,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  congr 1
  ext l m
  have hm : l=m := Subsingleton.elim _ _
  subst m
  simp

theorem ginibreFrameClosedIntervalTransferLog_assemble (a : Fin n → ℝ) (x : Fin n → X)
    (w : Fin n → I → ℂ) (s : T) :
    let B (i : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x i)
    let d := ginibreFrameClosingRowLogDiagonal a
    let η (i : J) (j : I) := star (ginibreFrameClosedShearRow a x w (i,j))
    ginibreFrameClosedIntervalTransferLog (ginibreFrameRankAssemble x a w) s =
      Real.log (ginibreMatrixTransferSize
        (ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s)) := by
  intro B d η
  let e : (I⊕Fin 1) ≃ Fin (k+1) := finSumFinEquiv
  let R := (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom
  let g (i : J) := ginibreFrameTriangularUnit
    (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x a w) i)
  change Real.log (ginibreMatrixTransferSize (ginibreLineIntervalProduct g s).val)=_
  rw [← ginibreMatrixTransferSize_reindexUnit e]
  have h : (Units.map R (ginibreLineIntervalProduct g s)).val =
      ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s := by
    let M := Matrix (I⊕Fin 1) (I⊕Fin 1) ℂ
    let Q := (Units.coeHom M).comp (Units.map R)
    unfold ginibreLineIntervalProduct
    change Q (List.ofFn _).prod=_
    rw [map_list_prod Q,List.map_ofFn]
    congr 2
    funext i
    exact ginibreFrameClosedTriangular_reindex a x w _
  rw [h]

end NHBandPoisson
