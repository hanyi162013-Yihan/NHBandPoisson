module

public import NHBandPoisson.GinibreLocalSpecialLinear
public import NHBandPoisson.GinibreClosedFrameTrace

/-! Summation of the linear frame terms leaves only the two traces of
the forward and backward frame increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

/-- The linear parts of the local special-Gaussian coefficients. -/
structure GinibreSpecialLinearBlocks (A : Type*) where
  leftMean : A
  rightMean : A
  topLeft : A
  topRight : A
  bottomLeft : A
  bottomRight : A

namespace GinibreSpecialLinearBlocks

def map {A B : Type*} (f : A → B) (b : GinibreSpecialLinearBlocks A) : GinibreSpecialLinearBlocks B where
  leftMean := f b.leftMean
  rightMean := f b.rightMean
  topLeft := f b.topLeft
  topRight := f b.topRight
  bottomLeft := f b.bottomLeft
  bottomRight := f b.bottomRight

def sum {J A : Type*} [Fintype J] [AddCommMonoid A]
    (b : J → GinibreSpecialLinearBlocks A) : GinibreSpecialLinearBlocks A where
  leftMean := ∑ i, (b i).leftMean
  rightMean := ∑ i, (b i).rightMean
  topLeft := ∑ i, (b i).topLeft
  topRight := ∑ i, (b i).topRight
  bottomLeft := ∑ i, (b i).bottomLeft
  bottomRight := ∑ i, (b i).bottomRight

end GinibreSpecialLinearBlocks

/-- Evaluate the six linear formulas on forward, backward, and adjoint data. -/
def ginibreSpecialLinearFormula {A : Type*} [AddCommGroup A] [Module ℂ A]
    (X Xadj Y Yadj : A) : GinibreSpecialLinearBlocks A :=
  let H := Y+Yadj
  let D := (1/3:ℂ) • (X+Xadj+H)
  ⟨(1/3:ℂ) • (X-D),(-1/3:ℂ) • (H-D),(-1/9:ℂ) • (Xadj+X-D),
    (1/9:ℂ) • (Xadj+H-D),(1/9:ℂ) • (H+X-D),(1/3:ℂ) • H-(1/9:ℂ) • (H+H-D)⟩

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J]
local notation "M" => Matrix F F ℂ

def ginibreSpecialLinearFrameBlocks (X Y : M) : GinibreSpecialLinearBlocks M :=
  ginibreSpecialLinearFormula X Xᴴ Y Yᴴ

theorem ginibreLocalSpecialCoefficients_affine_blocks [Nonempty F] (g h : M) {r : ℝ} (hr : 0≤r)
    (hr' : r≤1/16) (hg : ‖g-1‖≤r) (hh : ‖h-1‖≤r) :
    let d := ginibreSpecialLinearFrameBlocks (g-1) (h-1)
    let K := ginibreLocalSpecialEdgeCovariance g h
    let C : ℝ := 1000000
    GinibreAffineMatrixControl r C (ginibreLocalSpecialThetaLeft g h) ((1/3:ℂ) • (1:M)) d.leftMean ∧
    GinibreAffineMatrixControl r C (ginibreLocalSpecialThetaRight g h) ((-1/3:ℂ) • (1:M)) d.rightMean ∧
    GinibreAffineMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:M)) d.topLeft ∧
    GinibreAffineMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:M)) d.topRight ∧
    GinibreAffineMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:M)) d.bottomLeft ∧
    GinibreAffineMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:M)) d.bottomRight :=
  ginibreLocalSpecialCoefficients_affine g h hr hr' hg hh

omit [DecidableEq F] in
theorem sum_trace_ginibreSpecialLinearFrameBlocks (X Y : J → M) :
    let x := ∑ i, (X i).trace
    let y := ∑ i, (Y i).trace
    GinibreSpecialLinearBlocks.sum
        (fun i ↦ (ginibreSpecialLinearFrameBlocks (X i) (Y i)).map Matrix.trace)=
      ginibreSpecialLinearFormula x (star x) y (star y) := by
  intro x y
  have hStar (A : J → M) : (∑ i, (A i)ᴴ.trace)=star (∑ i, (A i).trace) := by
    simp only [Matrix.trace_conjTranspose]
    change (∑ i, (starRingEnd ℂ) (A i).trace)=(starRingEnd ℂ) (∑ i, (A i).trace)
    exact (map_sum (starRingEnd ℂ) _ _).symm
  simp only [GinibreSpecialLinearBlocks.sum,GinibreSpecialLinearBlocks.map,
    ginibreSpecialLinearFrameBlocks,ginibreSpecialLinearFormula,Matrix.trace_smul,Matrix.trace_add,
    Matrix.trace_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_eq_mul,← Finset.mul_sum,
    hStar,x,y]

/-- Entry into the spatially summed first-order estimate with common trace control. -/
theorem ginibreSpecialLinearFormula_trace_bounds (x y : ℂ) {E : ℝ} (hE : 0≤E)
    (hx : ‖x‖≤E) (hy : ‖y‖≤E) :
    let b := ginibreSpecialLinearFormula x (star x) y (star y)
    ‖b.leftMean‖≤4*E ∧ ‖b.rightMean‖≤4*E ∧ ‖b.topLeft‖≤4*E ∧
      ‖b.topRight‖≤4*E ∧ ‖b.bottomLeft‖≤4*E ∧ ‖b.bottomRight‖≤4*E := by
  let H := y+star y
  let D := (1/3:ℂ)*(x+star x+H)
  have hH : ‖H‖≤2*E := by
    unfold H
    exact (norm_add_le _ _).trans (by rw [norm_star]; linarith only [hy])
  have hThird : ‖(1/3:ℂ)‖=1/3 := by norm_num [norm_div]
  have hNinth : ‖(1/9:ℂ)‖=1/9 := by norm_num [norm_div]
  have hD : ‖D‖≤2*E := by
    unfold D
    rw [norm_mul,hThird]
    have hA := (norm_add_le (x+star x) H).trans (add_le_add (norm_add_le x (star x)) hH)
    rw [norm_star] at hA
    linarith only [hx,hA,hE]
  change ‖(1/3:ℂ)*(x-D)‖≤4*E ∧ ‖(-1/3:ℂ)*(H-D)‖≤4*E ∧
    ‖(-1/9:ℂ)*(star x+x-D)‖≤4*E ∧ ‖(1/9:ℂ)*(star x+H-D)‖≤4*E ∧
    ‖(1/9:ℂ)*(H+x-D)‖≤4*E ∧ ‖(1/3:ℂ)*H-(1/9:ℂ)*(H+H-D)‖≤4*E
  have hab {p q : ℂ} {A B : ℝ} (hp : ‖p‖≤A*E) (hq : ‖q‖≤B*E) :
      ‖p+q-D‖≤(A+B+2)*E :=
    (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hp hq)) hD).trans_eq (by ring))
  have hx' : ‖x‖≤1*E := by simpa only [one_mul] using hx
  have hxs : ‖star x‖≤1*E := by simpa only [norm_star] using hx'
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [norm_mul,hThird]
    have h := (norm_sub_le x D).trans (add_le_add hx hD)
    linarith only [h,hE]
  · rw [neg_div,norm_mul,norm_neg,hThird]
    have h := (norm_sub_le H D).trans (add_le_add hH hD)
    linarith only [h,hE]
  · rw [neg_div,norm_mul,norm_neg,hNinth]
    have h := hab hxs hx'
    linarith only [h,hE]
  · rw [norm_mul,hNinth]
    have h := hab hxs hH
    linarith only [h,hE]
  · rw [norm_mul,hNinth]
    have h := hab hH hx'
    linarith only [h,hE]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,hThird,hNinth]
    have h := hab hH hH
    linarith only [h,hH,hE]

theorem ginibreSpecialLinearFrameBlocks_closedTangent_trace_bounds {l k : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
    (hSize : ∀ i j, |(ginibreFrameClosedTangentField x i).1 j/2|≤1)
    (p q : Equiv.Perm (Fin (l+1))) :
    let y := ginibreFrameClosedTangentField x
    let f (i : Fin (l+1)) := ginibreFrameTriangular (y i)
    let E := ∑ i, ∑ j, ((y i).1 j/2)^2
    let B := GinibreSpecialLinearBlocks.sum (fun i ↦
      (ginibreSpecialLinearFrameBlocks ((f (p i))⁻¹-1) (f (q i)-1)).map Matrix.trace)
    ‖B.leftMean‖≤4*E ∧ ‖B.rightMean‖≤4*E ∧ ‖B.topLeft‖≤4*E ∧
      ‖B.topRight‖≤4*E ∧ ‖B.bottomLeft‖≤4*E ∧ ‖B.bottomRight‖≤4*E := by
  intro y f E B
  obtain ⟨hf,hfinv⟩ := norm_sum_trace_ginibreFrameClosedTangentField_minus_one_le x hSize
  have hp : ‖∑ i, ((f (p i))⁻¹-1).trace‖≤E := by
    rw [show (∑ i, ((f (p i))⁻¹-1).trace)=∑ i, ((f i)⁻¹-1).trace from
      Equiv.sum_comp p (fun i ↦ ((f i)⁻¹-1).trace)]
    exact hfinv
  have hq : ‖∑ i, (f (q i)-1).trace‖≤E := by
    rw [show (∑ i, (f (q i)-1).trace)=∑ i, (f i-1).trace from Equiv.sum_comp q (fun i ↦ (f i-1).trace)]
    exact hf
  unfold B
  rw [sum_trace_ginibreSpecialLinearFrameBlocks]
  exact ginibreSpecialLinearFormula_trace_bounds _ _ (by unfold E; positivity) hp hq

end NHBandPoisson
