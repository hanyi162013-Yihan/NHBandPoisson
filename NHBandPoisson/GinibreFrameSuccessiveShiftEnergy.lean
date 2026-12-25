module

public import NHBandPoisson.GinibreFrameSuccessiveClosure
public import NHBandPoisson.GinibreFrameAdditiveClosure
public import NHBandPoisson.GinibreFrameShiftEnergy

/-! The full successive closure differs from the additive field by a
single constant shear. Its exact quadratic cost is nonnegative. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {n k : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)
local notation "V" => (Fin k → ℂ)
local notation "J" => Fin (n+1)

def hermitianLastCoordinateSplitAddEquiv (k : ℕ) :
    HermitianMatrixCoordinates (k+1) ≃+ ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) where
  toEquiv := (hermitianLastCoordinateSplitEquiv k).toEquiv
  map_add' x y := by
    change hermitianLastCoordinateSplitEquiv k (x+y) =
      hermitianLastCoordinateSplitEquiv k x + hermitianLastCoordinateSplitEquiv k y
    simp only [hermitianLastCoordinateSplitEquiv_apply]
    rfl

theorem hermitianLastCoordinateSplitAddEquiv_apply (x : Y) :
    hermitianLastCoordinateSplitAddEquiv k x = hermitianLastCoordinateSplitEquiv k x := rfl

theorem hermitianLastCoordinateSplitAddEquiv_symm_apply (x : ℝ × (V × X)) :
    (hermitianLastCoordinateSplitAddEquiv k).symm x = (hermitianLastCoordinateSplitEquiv k).symm x := rfl

theorem ginibreFrameAdditiveCloseCoordinates_rankAssemble
    (x : Fin n → X) (a : Fin n → ℝ) (z : Fin n → V) (j : J) :
    hermitianLastCoordinateSplitAddEquiv k
      (ginibreFrameAdditiveCloseCoordinates (ginibreFrameRankAssemble x a z) j) =
      (Fin.snoc (α := fun _ ↦ ℝ) a (-∑ i, a i) j,
        (Fin.snoc (α := fun _ ↦ Fin k → ℂ) z (-∑ i, z i) j, ginibreFrameAdditiveCloseCoordinates x j)) := by
  have he (i : Fin n) : hermitianLastCoordinateSplitAddEquiv k
      (ginibreFrameRankAssemble x a z i) = (a i,(z i,x i)) :=
    (hermitianLastCoordinateSplitAddEquiv k).apply_symm_apply _
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_last,map_neg,map_sum]
    apply Prod.ext
    · simp only [Prod.fst_neg,Prod.fst_sum,he]
    · apply Prod.ext <;> simp only [Prod.snd_neg,Prod.snd_sum,Prod.fst_neg,Prod.fst_sum,he]
  · simpa only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_castSucc] using he i

theorem exists_ginibreFrameSuccessiveClosure_eq_add_constant (n k : ℕ)
    (y : Fin n → HermitianMatrixCoordinates k) :
    ∃ c : HermitianMatrixCoordinates k, c.1 = 0 ∧ ∀ j : Fin (n+1),
      ginibreFrameCloseCoordinates (ginibreFrameSuccessiveClosure n k y).1 j =
        ginibreFrameAdditiveCloseCoordinates y j + c := by
  induction k with
  | zero =>
    refine ⟨0,rfl,fun _ ↦ ?_⟩
    apply Prod.ext <;> (funext i; exact Fin.elim0 (by
      first | exact i | exact i.1))
  | succ k ih =>
    let r := ginibreFrameRankReadout y
    let x := r.1
    let a := r.2.1
    let z := r.2.2
    let u := (ginibreFrameSuccessiveClosure n k x).1
    let η : Fin (n+1) → Fin k → ℂ :=
      Fin.snoc (α := fun _ ↦ Fin k → ℂ) (fun i ↦ star (z i)) (-∑ i, star (z i))
    let s := ginibreFrameRowMeanShift (ginibreFrameClosingRowWeight a u) η
    let e := hermitianLastCoordinateSplitAddEquiv k
    obtain ⟨b,hb,hx⟩ := ih x
    let c := e.symm (0,(star s,b))
    have hY : ginibreFrameRankAssemble x a z = y := ginibreFrameRankAssemble_readout y
    have hC : ginibreFrameCloseCoordinates (ginibreFrameSuccessiveClosure n (k+1) y).1 =
        ginibreFrameExtendClosedRow a u z := by
      rw [← hY,ginibreFrameSuccessiveClosure_assemble,ginibreFrameExtendClosedRow_eq_close]
      rfl
    have hc : e c = (0,(star s,b)) := e.apply_symm_apply _
    refine ⟨c,?_,fun j ↦ ?_⟩
    · rw [hermitianLastCoordinateSplitAddEquiv_apply,hermitianLastCoordinateSplitEquiv_apply]
        at hc
      funext i
      refine Fin.lastCases (congrArg Prod.fst hc) (fun l ↦ ?_) i
      exact (congrFun (congrArg (fun p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ p.2.2.1) hc) l).trans (congrFun hb l)
    · apply e.injective
      rw [hC,map_add,hc,← hY,ginibreFrameAdditiveCloseCoordinates_rankAssemble]
      have hLeft : e (ginibreFrameExtendClosedRow a u z j) =
          (2*ginibreFrameClosingRowLogDiagonal a j,(star (η j+s),
            ginibreFrameCloseCoordinates u j)) := e.apply_symm_apply _
      rw [hLeft,hx j]
      apply Prod.ext
      · change 2*ginibreFrameClosingRowLogDiagonal a j = Fin.snoc (α := fun _ ↦ ℝ) a (-∑ i, a i) j+0
        unfold ginibreFrameClosingRowLogDiagonal
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last,add_zero]
          rw [← Finset.sum_div]
          ring
        · simp only [Fin.snoc_castSucc,add_zero]
          ring
      · apply Prod.ext
        · change star (η j+s) = Fin.snoc (α := fun _ ↦ Fin k → ℂ) z (-∑ i, z i) j + star s
          rw [star_add]
          congr 1
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [η,Fin.snoc_last,star_neg,star_sum,star_star]
          · simp only [η,Fin.snoc_castSucc,star_star]
        · rfl

theorem exists_ginibreFrameSuccessiveClosure_quadratic_eq
    (q : ℝ) (x : GinibreHermitianComponent k → RingIncrements (n+1)) :
    ∃ c : HermitianMatrixCoordinates k, c.1 = 0 ∧
      ginibreFrameCloseCoordinates
          (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates x)).1 =
        (fun i ↦ ginibrePositiveFrameTangentField x i + c) ∧
      ginibrePositiveFrameQuadratic q (ginibreFrameCloseCoordinates
          (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates x)).1) =
        ginibrePositiveFrameQuadratic q (ginibrePositiveFrameTangentField x) +
          (((1-q)/3)*((n+1:ℕ):ℝ))*ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates c) := by
  obtain ⟨c,hc,h⟩ := exists_ginibreFrameSuccessiveClosure_eq_add_constant n k
    (ginibreFrameTangentFreeCoordinates x)
  simp_rw [ginibreFrameAdditiveCloseCoordinates_tangent] at h
  exact ⟨c,hc,funext h,(congrArg (ginibrePositiveFrameQuadratic q) (funext h)).trans
    (ginibrePositiveFrameQuadratic_tangentField_add_constant q x c)⟩

end NHBandPoisson
