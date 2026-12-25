module

public import NHBandPoisson.GinibreFrameConditionalRowIntegral
public import NHBandPoisson.GinibreFrameSuccessiveClosure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The triangular closure is a measurable coordinate change between
the additive array and the array used by the conditional kernels. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => Fin l→HermitianMatrixCoordinates k
local notation "Z" => Fin l→Fin k→ℂ

theorem bijective_ginibreFrameClosingUpperRowShift (a : Fin l→ℝ) (x : X) :
    Function.Bijective (ginibreFrameClosingUpperRowShift a x) := by
  let E := ginibreFrameClosingRowWeight a x
  let L := (ginibreFrameFreeRowShift E).restrictScalars ℝ
  have hE := isUnit_det_sum_ginibreFrameClosingRowWeight a x
  have hLast := isUnit_det_ginibreFrameClosingRowWeight a x (Fin.last l)
  have hDet : L.det≠0 := by
    change ((ginibreFrameFreeRowShift E).restrictScalars ℝ).det≠0
    rw [det_real_ginibreFrameFreeRowShift_eq_ratio E hE]
    exact div_ne_zero (Complex.normSq_pos.mpr hLast.ne_zero).ne'
      (Complex.normSq_pos.mpr ((isUnit_ginibreFrameMeanWeight_det E hE).ne_zero)).ne'
  have hKer : LinearMap.ker L=⊥ := by
    by_contra h
    exact hDet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hC : Function.Involutive (ginibreFrameConjugateRow (k:=k) (n:=l)) := by
    intro z
    funext i j
    exact star_star _
  exact ⟨hC.injective.comp ((LinearMap.ker_eq_bot.mp hKer).comp hC.injective),
    surjective_ginibreFrameClosingUpperRowShift a x⟩

set_option maxHeartbeats 5300000 in
theorem bijective_ginibreFrameSuccessiveClosure_fst (l k : ℕ) :
    Function.Bijective (fun x : Fin l→HermitianMatrixCoordinates k ↦ (ginibreFrameSuccessiveClosure l k x).1) := by
  induction k with
  | zero => exact Function.bijective_id
  | succ k ih =>
    let C (x : Fin l→HermitianMatrixCoordinates k) := (ginibreFrameSuccessiveClosure l k x).1
    let A := (Fin l→HermitianMatrixCoordinates k)×(Fin l→ℝ)×(Fin l→Fin k→ℂ)
    let T : (Fin l→HermitianMatrixCoordinates (k+1))→A := ginibreFrameRankReadout
    have hRec (y : Fin l→HermitianMatrixCoordinates (k+1)) : (ginibreFrameSuccessiveClosure l (k+1) y).1=
        ginibreFrameRankAssemble (C (T y).1) (T y).2.1
          (ginibreFrameClosingUpperRowShift (T y).2.1 (C (T y).1) (T y).2.2) := rfl
    constructor
    · intro x y h
      change (ginibreFrameSuccessiveClosure l (k+1) x).1=(ginibreFrameSuccessiveClosure l (k+1) y).1 at h
      rw [hRec,hRec] at h
      have hr := congrArg T h
      simp only [T,ginibreFrameRankReadout_assemble] at hr
      injection hr with hC hTail
      injection hTail with ha hs
      have h₀ : (T x).1=(T y).1 := ih.injective hC
      rw [h₀,ha] at hs
      have hz : (T x).2.2=(T y).2.2 :=
        (bijective_ginibreFrameClosingUpperRowShift (T y).2.1 (C (T y).1)).injective hs
      have hT : T x=T y := Prod.ext h₀ (Prod.ext ha hz)
      exact (ginibreFrameRankAssemble_readout x).symm.trans
        ((congrArg (fun t ↦ ginibreFrameRankAssemble t.1 t.2.1 t.2.2) hT).trans (ginibreFrameRankAssemble_readout y))
    · intro y
      obtain ⟨x,hx⟩ := ih.surjective (T y).1
      obtain ⟨z,hz⟩ := (bijective_ginibreFrameClosingUpperRowShift (T y).2.1 (T y).1).surjective (T y).2.2
      refine ⟨ginibreFrameRankAssemble x (T y).2.1 z,?_⟩
      change (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameRankAssemble x (T y).2.1 z)).1=y
      rw [hRec]
      simp only [T,ginibreFrameRankReadout_assemble]
      change ginibreFrameRankAssemble (C x) (T y).2.1 (ginibreFrameClosingUpperRowShift (T y).2.1 (C x) z)=y
      rw [show C x=(T y).1 from hx,hz]
      exact ginibreFrameRankAssemble_readout y

def ginibreFrameSuccessiveClosureEquiv (l k : ℕ) :
    (Fin l→HermitianMatrixCoordinates k) ≃ᵐ (Fin l→HermitianMatrixCoordinates k) := by
  let f (x : Fin l→HermitianMatrixCoordinates k) := (ginibreFrameSuccessiveClosure l k x).1
  have hf : Measurable f := (measurable_ginibreFrameSuccessiveClosure l k).fst
  have hB : Function.Bijective f := bijective_ginibreFrameSuccessiveClosure_fst l k
  let e := Equiv.ofBijective f hB
  let _ : StandardBorelSpace (Fin k→ℝ) := StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace (FlagLowerEntry k→ℂ) := StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace (HermitianMatrixCoordinates k) := StandardBorelSpace.prod
  let _ : StandardBorelSpace (Fin l→HermitianMatrixCoordinates k) := StandardBorelSpace.pi_countable
  have he : MeasurableEmbedding f := hf.measurableEmbedding hB.injective
  refine ⟨e,hf,?_⟩
  have h : e.symm=he.invFun := by
    funext y
    obtain ⟨x,rfl⟩ := hB.surjective y
    exact (e.symm_apply_apply x).trans (he.leftInverse_invFun x).symm
  rw [h]
  exact he.measurable_invFun

end NHBandPoisson
