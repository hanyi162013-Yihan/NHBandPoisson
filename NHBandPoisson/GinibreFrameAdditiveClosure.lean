module

public import NHBandPoisson.GinibreFrameTangentFreeVolume

/-! Adding the negative sum as the last increment recovers the full tangent field. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

variable {k n : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k
local notation "T" => RingIncrements (n+1)

def ginibreFrameAdditiveCloseCoordinates (x : Fin n → X) : Fin (n+1) → X :=
  Fin.snoc x (-∑ i, x i)

theorem continuous_ginibreFrameAdditiveCloseCoordinates :
    Continuous (ginibreFrameAdditiveCloseCoordinates (k:=k) (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_last]
    exact (continuous_finsetSum _ (fun j _ ↦ continuous_apply j)).neg
  · simp only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_castSucc]
    exact continuous_apply j

def ginibreHermitianTangentComponentLinear (p : K) : X →ₗ[ℝ] ℝ where
  toFun x := ginibreHermitianTangentComponent x p
  map_add' x y := by
    rcases p with i|p
    · rfl
    · rcases p with p|p
      · change Real.sqrt 2*(x.2 p+y.2 p).re=_
        rw [Complex.add_re,mul_add]
        rfl
      · change Real.sqrt 2*(x.2 p+y.2 p).im=_
        rw [Complex.add_im,mul_add]
        rfl
  map_smul' a x := by
    rcases p with i|p
    · rfl
    · rcases p with p|p
      · change Real.sqrt 2*(a • x.2 p).re=a*(Real.sqrt 2*(x.2 p).re)
        rw [Complex.smul_re,smul_eq_mul]
        ring
      · change Real.sqrt 2*(a • x.2 p).im=a*(Real.sqrt 2*(x.2 p).im)
        rw [Complex.smul_im,smul_eq_mul]
        ring

theorem ginibreFrameAdditiveCloseCoordinates_tangent (x : K → T) :
    ginibreFrameAdditiveCloseCoordinates (ginibreFrameTangentFreeCoordinates x) =
      ginibrePositiveFrameTangentField x := by
  let y := ginibrePositiveFrameTangentField x
  have hSum (p : K) : ginibreHermitianTangentComponentLinear p (∑ i, y i)=0 := by
    rw [map_sum]
    change (∑ i, ginibreHermitianTangentComponent (ginibrePositiveFrameTangentField x i) p)=0
    simp only [ginibreHermitianTangentComponent_tangentField]
    exact (x p).property
  have hZero : ∑ i, y i=0 := by
    have hComp : ginibreHermitianTangentComponent (∑ i, y i)=ginibreHermitianTangentComponent (0:X) := by
      funext p
      exact (hSum p).trans ((ginibreHermitianTangentComponentLinear p).map_zero).symm
    have h := congrArg ginibreHermitianTangentOfComponents hComp
    simpa only [ginibreHermitianTangentOfComponents_component] using h
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_last,ginibreFrameTangentFreeCoordinates]
    rw [Fin.sum_univ_castSucc] at hZero
    exact (eq_neg_of_add_eq_zero_right hZero).symm
  · simp only [ginibreFrameAdditiveCloseCoordinates,Fin.snoc_castSucc,ginibreFrameTangentFreeCoordinates]

end NHBandPoisson
