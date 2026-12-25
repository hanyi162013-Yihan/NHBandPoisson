module

public import NHBandPoisson.GinibreFrameClosedTransfer
public import NHBandPoisson.GinibreFrameTransferRankRecursion

/-! The transfer recursion also works for open positive-coordinate
fields. No endpoint equation enters the deterministic estimate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "I" => Fin k
local notation "J" => Fin L
local notation "X" => HermitianMatrixCoordinates k
local notation "T" => GinibreLineInterval L

def crossoverOpenFrameIntervalTransferLog (x : J → X) (s : T) : ℝ :=
  ginibreFrameIntervalTransferLog (fun i => ginibreFrameTriangularUnit (x i)) s

def crossoverOpenFrameDisjointTransferLog (j : ℕ) (x : J → X) : ℝ :=
  ginibreDisjointIntervalSumMaximum j (crossoverOpenFrameIntervalTransferLog x)

theorem measurable_crossoverOpenFrameIntervalTransferLog (s : T) :
    Measurable (fun x : J → X ↦ crossoverOpenFrameIntervalTransferLog x s) := by
  let g (x : J → X) (i : J) := ginibreFrameTriangularUnit (x i)
  let P (x : J → X) := (ginibreLineIntervalProduct (g x) s).val
  have hP : Measurable P := by
    have h (x : J → X) : P x=(List.ofFn
        (ginibreIntervalSlice (fun j ↦ ginibreFrameTriangular (x j))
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
      (measurable_pi_apply a)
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

theorem measurable_crossoverOpenFrameDisjointTransferLog (j : ℕ) :
    Measurable (crossoverOpenFrameDisjointTransferLog (L:=L) (k:=k) j) := by
  let ss := ginibreDisjointLineIntervalFamilies L j
  let f (s : Finset T) (x : J → X) := ∑ i∈s, crossoverOpenFrameIntervalTransferLog x i
  have hf (s : Finset T) : Measurable (f s) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_crossoverOpenFrameIntervalTransferLog i)
  change Measurable (fun x ↦ ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) (fun s ↦ f s x))
  rw [show (fun x ↦ ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) (fun s ↦ f s x)) =
      ss.sup' (ginibreDisjointLineIntervalFamilies_nonempty _ _) f by
    funext x
    exact (Finset.sup'_apply (ginibreDisjointLineIntervalFamilies_nonempty _ _) f x).symm]
  exact Finset.measurable_sup' _ (fun s _ ↦ hf s)

theorem crossoverOpenFrameIntervalTransferLog_assemble (x : J → X)
    (a : J → ℝ) (z : J → I → ℂ) (s : T) :
    let B (i : J) := ginibreFrameTriangularUnit (x i)
    let d (i : J) := a i/2
    let η (i : J) (j : I) := star (z i j)
    crossoverOpenFrameIntervalTransferLog (ginibreFrameRankAssemble x a z) s =
      ginibreFrameRowIntervalTransferLog B d η s := by
  intro B d η
  let e : (I⊕Fin 1) ≃ Fin (k+1) := finSumFinEquiv
  let L₀ := (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom
  let g (i : J) := ginibreFrameTriangularUnit (ginibreFrameRankAssemble x a z i)
  change Real.log (ginibreMatrixTransferSize (ginibreLineIntervalProduct g s).val)=_
  rw [← ginibreMatrixTransferSize_reindexUnit e]
  have h : (Units.map L₀ (ginibreLineIntervalProduct g s)).val =
      ginibreLineIntervalProduct (fun i ↦ ginibreFrameRow (B i) (d i) (η i)) s := by
    let M := Matrix (I⊕Fin 1) (I⊕Fin 1) ℂ
    let Q := (Units.coeHom M).comp (Units.map L₀)
    unfold ginibreLineIntervalProduct
    change Q (List.ofFn _).prod=_
    rw [map_list_prod Q,List.map_ofFn]
    congr 2
    funext i
    let j := ginibreIntervalSite (Nat.le_of_lt_succ s.val.2.isLt) i
    change (ginibreFrameTriangular (ginibreFrameRankAssemble x a z j)).submatrix e e =
      ginibreFrameRow (B j) (d j) (η j)
    unfold ginibreFrameRankAssemble
    rw [ginibreFrameTriangular_splitLast (a j) (z j) (x j)]
    unfold ginibreFrameRow
    simp only [B,d,η,ginibreFrameTriangularUnit_val]
    congr 1
    ext i j
    have he : i=j := Subsingleton.elim _ _
    subst j
    simp
  change Real.log (ginibreMatrixTransferSize ((Units.map L₀ (ginibreLineIntervalProduct g s)).val)) = _
  rw [h]
  rfl

theorem crossoverOpenFrameDisjointTransferLog_assemble_le (hk : 0 < k)
    (x : J → X) (a : J → ℝ) (z : J → I → ℂ) (j : ℕ) :
    let B (i : J) := ginibreFrameTriangularUnit (x i)
    let d (i : J) := a i/2
    let Y := ginibreLineIntervalScalarCoordinates d
    let Z := ginibreSiteComplexRealification z
    let D := ginibreLinearSupport (ginibreDisjointIntervalVectors
      (fun _ : J ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (ginibreCutIntervals L) j) Y
    let G := ginibreLinearSupport (ginibreDisjointIntervalVectors
      (ginibreComplexIntervalWeights (ginibreFrameRowPrefixWeight B d)) (ginibreCutIntervals L) j) Z
    crossoverOpenFrameDisjointTransferLog j (ginibreFrameRankAssemble x a z) ≤
      2*crossoverOpenFrameDisjointTransferLog j x+2*D+((k+1:ℝ)*Real.sqrt (k:ℝ))*G := by
  intro B d Y Z D G
  have he : crossoverOpenFrameIntervalTransferLog (ginibreFrameRankAssemble x a z) =
      ginibreFrameRowIntervalTransferLog B d (fun i j => star (z i j)) :=
    funext (crossoverOpenFrameIntervalTransferLog_assemble x a z)
  unfold crossoverOpenFrameDisjointTransferLog
  rw [he]
  have h := ginibreFrameDisjointIntervalTransferRankRecursion hk B d (fun i j => star (z i j)) j
  dsimp only at h
  have hZ : (fun i => star (fun j => star (z i j))) = z := by
    funext i j
    exact star_star _
  rw [hZ] at h
  exact h

theorem crossoverOpenFrameDisjointTransferLog_rank_one_le
    (x : J → HermitianMatrixCoordinates 0) (a : J → ℝ) (z : J → Fin 0 → ℂ) (j : ℕ) :
    let d (i : J) := a i/2
    let Y := ginibreLineIntervalScalarCoordinates d
    crossoverOpenFrameDisjointTransferLog j (ginibreFrameRankAssemble x a z) ≤
      ginibreLinearSupport (ginibreDisjointIntervalVectors
        (fun _ : J => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (ginibreCutIntervals L) j) Y := by
  intro d Y
  let B (i : J) := ginibreFrameTriangularUnit (x i)
  let η (i : J) (j : Fin 0) := star (z i j)
  have he : crossoverOpenFrameIntervalTransferLog (ginibreFrameRankAssemble x a z) =
      ginibreFrameRowIntervalTransferLog B d η :=
    funext (crossoverOpenFrameIntervalTransferLog_assemble x a z)
  unfold crossoverOpenFrameDisjointTransferLog
  rw [he]
  apply Finset.sup'_le
  intro ss hss
  have h (s : T) :
      ginibreFrameRowIntervalTransferLog B d η s ≤ ginibreCutIntervalExcursion Y (ginibreLineIntervalSites s) := by
    unfold ginibreFrameRowIntervalTransferLog
    rw [ginibreFrameRow_lineIntervalProduct]
    let u : Fin 0 → ℂ := (∑ i∈ginibreLineIntervalSites s, η i ᵥ* ginibreFrameRowPrefixWeight B d i) ᵥ*
      ginibreFrameRowPrefixWeightInverse B d (ginibreLineIntervalLeftSite s)
    let m := ∑ i, ginibreIntervalSlice d s.val.1.val s.val.2.val (Nat.le_of_lt_succ s.val.2.isLt) i
    have hu : u=0 := Subsingleton.elim _ _
    have hBound := ginibreFrameRow_transferSize_le (ginibreLineIntervalProduct B s) m u
    have hUnit (A : Matrix (Fin 0) (Fin 0) ℂ) : ginibreMatrixTransferSize A = 1 := by
      rw [show A=0 from Subsingleton.elim _ _]
      simp [ginibreMatrixTransferSize]
    rw [hUnit,hu,norm_zero] at hBound
    simp only [one_mul,mul_zero,add_zero,mul_one] at hBound
    change Real.log (ginibreMatrixTransferSize (ginibreFrameRow (ginibreLineIntervalProduct B s) m u)) ≤ _
    rw [hu]
    refine (Real.log_le_log (ginibreMatrixTransferSize_pos _) hBound).trans ?_
    rw [Real.log_exp]
    exact abs_sum_ginibreLineIntervalSlice_le_excursion d s le_rfl
  obtain ⟨hInj,hCard,hMem,hDisj⟩ := ginibreDisjointLineIntervalFamilies_sites hss
  have hSum := sum_ginibreCutIntervalExcursion_le_support Y (ss.image ginibreLineIntervalSites)
    j hCard hMem hDisj
  rw [Finset.sum_image hInj] at hSum
  exact (Finset.sum_le_sum (fun s _ => h s)).trans hSum

end NHBandPoisson
