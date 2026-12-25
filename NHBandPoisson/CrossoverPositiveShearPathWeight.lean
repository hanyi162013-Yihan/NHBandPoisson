module

public import NHBandPoisson.CrossoverFrameFrozenPathWeight
public import NHBandPoisson.GinibreFrameConditionalWeights

/-! The frozen weights admit a path readout with strictly positive
diagonal throughout the continuum path space. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

def crossoverPositiveShearPathWeight (k : ℕ) (p : X[k]×unitInterval) : M[k] :=
  fun i j ↦ if i<j then 0 else if i=j then (Real.exp (p.1.1 p.2 i):ℂ) else p.1.2 p.2 i j

theorem continuous_crossoverPositiveShearPathWeight (k : ℕ) :
    Continuous (crossoverPositiveShearPathWeight k) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  unfold crossoverPositiveShearPathWeight
  split_ifs
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_apply i).comp (continuous_fst.fst.eval continuous_snd)))
  · exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.snd.eval continuous_snd))

theorem crossoverPositiveShearPathWeight_lower_and_diag (k : ℕ) (p : X[k]×unitInterval) :
    (crossoverPositiveShearPathWeight k p).IsLowerTriangular ∧
      ∀ i,0<(crossoverPositiveShearPathWeight k p i i).re := by
  constructor
  · intro i j hij
    exact ite_eq_left hij
  · intro i
    simp only [crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true]
    exact Real.exp_pos _

def crossoverPositiveShearFrozenPaths (k l : ℕ) (f : F[k,l]) : X[k] :=
  let w := ginibreTangentFrozenClosingWeight f
  (crossoverLatticeInterpolatedPath l (Fin.snoc
    (α:=fun _ ↦ Fin k→ℝ) (fun j i ↦ Real.log ((w j i i).re)) (fun _ ↦ 0)),
    crossoverLatticeInterpolatedPath l (Fin.snoc (α:=fun _ ↦ Fin k→Fin k→ℂ)
      (fun j a b ↦ w j a b) (fun a b ↦ (1:M[k]) a b)))

theorem crossoverPositiveShearFrozenPaths_at_grid {k l : ℕ} (f : F[k,l]) (j : Fin (l+1)) :
    crossoverPositiveShearPathWeight k (crossoverPositiveShearFrozenPaths k l f,crossoverGridEndpoint l j.castSucc)=
      ginibreTangentFrozenClosingWeight f j := by
  obtain ⟨hTri,hDiag⟩ := ginibreFrameClosingRowWeight_lower_and_diag
    (fun i : Fin l ↦ ginibreTangentFrozenDiagonal f i.castSucc)
    (ginibreFrameSuccessiveClosure l k
      (ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents f))).1 j
  have hZero (a b : Fin k) (hab : a<b) : ginibreTangentFrozenClosingWeight f j a b=0 := hTri hab
  have hPos (a : Fin k) : 0<(ginibreTangentFrozenClosingWeight f j a a).re := by
    unfold ginibreTangentFrozenClosingWeight
    rw [hDiag a,Complex.ofReal_re]
    exact Real.exp_pos _
  have hReal (a : Fin k) : ((ginibreTangentFrozenClosingWeight f j a a).re:ℂ)=
      ginibreTangentFrozenClosingWeight f j a a := by
    unfold ginibreTangentFrozenClosingWeight
    rw [hDiag a,Complex.ofReal_re]
  ext a b
  unfold crossoverPositiveShearPathWeight crossoverPositiveShearFrozenPaths
  dsimp only
  rw [crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→ℝ),
    crossoverLatticeInterpolatedPath_at_grid (E:=Fin k→Fin k→ℂ)]
  rw [Fin.snoc_castSucc (α:=fun _ ↦ Fin k→ℝ),Fin.snoc_castSucc (α:=fun _ ↦ Fin k→Fin k→ℂ)]
  split_ifs with hab he
  · exact (hZero a b hab).symm
  · subst b
    rw [Real.exp_log (hPos a),hReal]
  · rfl

theorem measurable_crossoverPositiveShearFrozenPaths (k l : ℕ) :
    Measurable (crossoverPositiveShearFrozenPaths k l) := by
  let w (f : F[k,l]) := ginibreTangentFrozenClosingWeight f
  have hw : Measurable w := measurable_ginibreTangentFrozenClosingWeight
  have hFirst : Measurable (fun f : F[k,l] ↦ Fin.snoc
      (α:=fun _ ↦ Fin k→ℝ) (fun j i ↦ Real.log ((w f j i i).re)) (fun _ ↦ 0)) := by
    apply measurable_pi_iff.mpr
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_const
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact measurable_pi_iff.mpr fun i ↦ Real.measurable_log.comp
        (Complex.measurable_re.comp (((measurable_pi_apply j).comp hw).eval_matrix (i:=i) (j:=i)))
  have hSecond : Measurable (fun f : F[k,l] ↦
      Fin.snoc (α:=fun _ ↦ Fin k→Fin k→ℂ) (fun j a b ↦ w f j a b)
        (fun a b ↦ (1:M[k]) a b)) := by
    apply measurable_pi_iff.mpr
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_const
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
        (((measurable_pi_apply j).comp hw).eval_matrix (i:=a) (j:=b))
  exact ((continuous_crossoverLatticeInterpolatedPath l).measurable.comp hFirst).prodMk
    ((continuous_crossoverLatticeInterpolatedPath l).measurable.comp hSecond)

end NHBandPoisson
