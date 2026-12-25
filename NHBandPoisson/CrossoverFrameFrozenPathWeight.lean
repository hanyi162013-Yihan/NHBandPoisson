module

public import NHBandPoisson.CrossoverLatticeInterpolation
public import NHBandPoisson.GinibreFrameActualPrefix

/-! The next shear weight is a continuous function of the last diagonal
path and the inverse partial products of the leading block. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "A[" k "]" => (Fin k→Fin k→ℂ)
local notation "X[" k "]" => C(unitInterval,ℝ)×C(unitInterval,A[k])
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

def crossoverFrameFrozenPathWeight (k : ℕ) (p : X[k]×unitInterval) : M[k] :=
  (Real.exp (p.1.1 p.2):ℂ) • p.1.2 p.2

theorem continuous_crossoverFrameFrozenPathWeight (k : ℕ) :
    Continuous (crossoverFrameFrozenPathWeight k) := by
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_fst.fst.eval continuous_snd))).smul (continuous_fst.snd.eval continuous_snd)

def crossoverFrameFrozenPaths (k l : ℕ) (f : F[k,l]) : X[k] :=
  let a (j : Fin l) := ginibreTangentFrozenDiagonal f j.castSucc
  let x := ginibreTangentFrozenLeadingComponents f
  let A (i : Fin (l+1)) := ∑ j,ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j
  let B (i : Fin (l+1)) (a b : Fin k) :=
    ((ginibreFrameActualTangentPrefix x i)⁻¹ : M[k]ˣ).val a b
  (crossoverLatticeInterpolatedPath l (Fin.snoc (α:=fun _ ↦ ℝ) A 0),
    crossoverLatticeInterpolatedPath l (Fin.snoc (α:=fun _ ↦ A[k]) B (fun a b ↦ (1:M[k]) a b)))

theorem crossoverFrameFrozenPathWeight_at_grid {k l : ℕ} (f : F[k,l]) (i : Fin (l+1)) :
    crossoverFrameFrozenPathWeight k (crossoverFrameFrozenPaths k l f,crossoverGridEndpoint l i.castSucc) =
      ginibreTangentFrozenClosingWeight f i := by
  unfold crossoverFrameFrozenPathWeight crossoverFrameFrozenPaths
  dsimp only
  rw [crossoverLatticeInterpolatedPath_at_grid (E:=ℝ),
    crossoverLatticeInterpolatedPath_at_grid (E:=A[k])]
  rw [Fin.snoc_castSucc (α:=fun _ ↦ ℝ),Fin.snoc_castSucc (α:=fun _ ↦ A[k])]
  rfl

theorem measurable_crossoverFrameFrozenPaths (k l : ℕ) :
    Measurable (crossoverFrameFrozenPaths k l) := by
  let a (f : F[k,l]) (j : Fin l) := ginibreTangentFrozenDiagonal f j.castSucc
  let x := ginibreTangentFrozenLeadingComponents (k:=k) (n:=l)
  let A (f : F[k,l]) (i : Fin (l+1)) :=
    ∑ j,ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal (a f)) i j
  let B (f : F[k,l]) (i : Fin (l+1)) (a b : Fin k) :=
    ((ginibreFrameActualTangentPrefix (x f) i)⁻¹ : M[k]ˣ).val a b
  have ha (j : Fin l) : Measurable (fun f ↦ a f j) := by
    exact (measurable_pi_apply j.castSucc).comp
      (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Fin.last k))))
  have hA (i : Fin (l+1)) : Measurable (fun f ↦ A f i) := by
    unfold A
    apply Finset.measurable_fun_sum
    intro j _
    let j' : Fin l := ⟨j.val,by omega⟩
    change Measurable (fun f ↦ ginibreFrameClosingRowLogDiagonal (a f) j'.castSucc)
    simp only [ginibreFrameClosingRowLogDiagonal,Fin.snoc_castSucc]
    exact (ha j').div_const 2
  have hB (i : Fin (l+1)) : Measurable (fun f ↦ B f i) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    exact (((measurable_ginibreFrameActualTangentPrefix_inv_val i).eval_matrix (i:=a) (j:=b)).comp
      measurable_ginibreTangentFrozenLeadingComponents)
  have hAc : Measurable (fun f ↦ Fin.snoc (α:=fun _ ↦ ℝ) (A f) 0) := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_const
    | cast j => simpa only [Fin.snoc_castSucc] using hA j
  have hBc : Measurable (fun f ↦ Fin.snoc (α:=fun _ ↦ A[k]) (B f) (fun a b ↦ (1:M[k]) a b)) := by
    apply measurable_pi_iff.mpr
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last (α:=fun _ ↦ A[k])]
      exact measurable_const
    | cast j =>
      simp only [Fin.snoc_castSucc (α:=fun _ ↦ A[k])]
      exact hB j
  exact ((continuous_crossoverLatticeInterpolatedPath l).measurable.comp hAc).prodMk
    ((continuous_crossoverLatticeInterpolatedPath l).measurable.comp hBc)

end NHBandPoisson
