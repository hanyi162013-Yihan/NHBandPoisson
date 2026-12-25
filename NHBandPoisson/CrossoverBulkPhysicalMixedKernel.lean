module

public import NHBandPoisson.CrossoverBulkPhysicalMixedCoefficients
public import NHBandPoisson.CrossoverBulkMixedKernel
public import NHBandPoisson.CrossoverBulkFlavorTraceSplit
public import NHBandPoisson.CrossoverBulkPositiveMixedBridge

/-! The positive–compact part of the physical scalar trace-log coefficient
is a scalar cyclic convolution of the two site traces. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Fin.IntCast Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverBulkFlatLeftScalar (c : Fin 9) : ℂ :=
  ![1,1/3,-1/3,1/3,-1/3,2/9,2/9,1/9,1/9] c

def crossoverBulkFlatRightScalar (a : ℂ) (c : Fin 9) : ℂ :=
  ![((1-‖a‖^2:ℝ):ℂ),1,1,1,1,1,1,1,1] c

def crossoverBulkTermScalar (a : ℂ) (c : Fin 9) : ℂ :=
  ![1,a,a,-star a,-star a,1,1,1,1] c

def crossoverBulkMixedBaseKernel (a : ℂ) (c d : Fin 9) (j : J) : ℂ :=
  let u := crossoverRankOneRegularTermTemplate l c
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  (if d=c ∧ j=0 then
    G⁻¹ (ginibreSiteEdgeLabel u.colSite u.offset) (ginibreSiteEdgeLabel u.rowSite 0)*
      crossoverBulkTermScalar a c else 0) -
    crossoverRankOneRegularTraceLagCoefficient l a c d j*
      (crossoverBulkTermScalar a c*crossoverBulkTermScalar a d)*
      crossoverBulkFlatLeftScalar d*crossoverBulkFlatRightScalar a c

def crossoverBulkPhysicalMixedKernel (a : ℂ) (j : J) : ℂ :=
  ∑ c : Fin 9,∑ d : Fin 9,
    crossoverBulkMixedStencilKernel (crossoverBulkMixedBaseKernel a c d)
      (fun u ↦ (crossoverBulkPositiveTraceStencil c u:ℂ)/2)
      (fun v ↦ (-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) d v:ℂ))
      (fun u ↦ Int.cast (crossoverBulkTraceStencilOffset u))
      (fun v ↦ Int.cast (crossoverBulkTraceStencilOffset v)) j

theorem ginibreRingScalarDeterminantTerms_flat_scalars (a : ℂ) (R R₁ V V₁ : J→M)
    (A B : J→Block) (c : Fin 9) :
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    (T c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
    (T c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
    (T c).scalar=crossoverBulkTermScalar a c := by
  fin_cases c <;>
    simp [ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,crossoverBulkFlatLeftScalar,
      crossoverBulkFlatRightScalar,crossoverBulkTermScalar]

private theorem crossoverBulkFrameTrace_eq_half (x : X) :
    crossoverBulkFrameTrace x=(hermitianMatrixOfCoordinates x).trace.re/2 := by
  simp only [crossoverBulkFrameTrace,Matrix.trace,Matrix.diag_apply,Complex.re_sum,
    hermitianMatrixOfCoordinates_diag,Complex.ofReal_re,Finset.sum_div]

set_option maxHeartbeats 6500000 in
theorem trace_shiftedTensorTerms_mixed_eq_crossoverBulkPhysicalMixedKernel (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R V Y : J→M) (A : J→Block) (x : J→X) (hY : ∀ i,(Y i).IsHermitian) :
    let T := ginibreRingScalarDeterminantTerms a R
      (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i)
      V (fun i ↦ (-Complex.I) • Y i) A (fun j ↦ crossoverBulkPhysicalSpecialLinear (x (prev j)) (x j))
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let U := ∑ c,(T c).embed (T c).leftLinearTensor
    let W := ∑ c,(T c).embed (T c).rightLinearTensor
    let E := ∑ c,(T c).embed (T c).mixedQuadraticTensor
    (G₀⁻¹*E).trace-((G₀⁻¹*U)*(G₀⁻¹*W)).trace=
      crossoverBulkMixedMassLag (crossoverBulkPhysicalMixedKernel a)
        (hermitianMatrixOfCoordinates ∘ x) (fun i ↦ (Y i).trace.re) := by
  intro T G₀ U W E
  let b (i : J) := (hermitianMatrixOfCoordinates (x i)).trace.re
  let y (i : J) := (Y i).trace.re
  let s (u : Fin 3) : J := Int.cast (crossoverBulkTraceStencilOffset u)
  let L (c : Fin 9) (u : Fin 3) : ℂ := (crossoverBulkPositiveTraceStencil c u:ℂ)/2
  let D (d : Fin 9) (v : Fin 3) : ℂ := (-Complex.I)*(crossoverBulkCompactTraceStencil (‖a‖^2) d v:ℂ)
  have hl (c : Fin 9) (i : J) : ((T c).linearLeft i).trace=∑ u,L c u*(b (i+s u):ℂ) := by
    rw [show ((T c).linearLeft i).trace=_ from ginibreRingScalarDeterminantTerms_trace_linearLeft
      a R _ V _ A x c i, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Complex.ofReal_mul,crossoverBulkFrameTrace_eq_half,Complex.ofReal_div,Complex.ofReal_ofNat]
    unfold L s b
    ring
  have hr (d : Fin 9) (i : J) : ((T d).linearRight i).trace=∑ v,D d v*(y (i+s v):ℂ) := by
    rw [show ((T d).linearRight i).trace=_ from ginibreRingScalarDeterminantTerms_trace_linearRight_compact
      a R V Y A _ hY d i, Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Complex.ofReal_mul]
    unfold D y s
    ring
  let t (c : Fin 9) := crossoverRankOneRegularTermTemplate l c
  have hTag (c : Fin 9) :
      ((T c).rowSite,(T c).colSite,(T c).offset)=((t c).rowSite,(t c).colSite,(t c).offset) := by
    fin_cases c <;> rfl
  have hOff (c : Fin 9) := congrArg (fun z : Bool×Bool×J ↦ z.2.2) (hTag c)
  have hRow (c : Fin 9) := congrArg (fun z : Bool×Bool×J ↦ z.1) (hTag c)
  have hCol (c : Fin 9) := congrArg (fun z : Bool×Bool×J ↦ z.2.1) (hTag c)
  dsimp only at hOff hRow hCol
  have hFlat (c : Fin 9) : (T c).flatLeft=crossoverBulkFlatLeftScalar c • (1:M) ∧
    (T c).flatRight=crossoverBulkFlatRightScalar a c • (1:M) ∧
    (T c).scalar=crossoverBulkTermScalar a c :=
    ginibreRingScalarDeterminantTerms_flat_scalars a R _ V _ A _ c
  have hCoef (c d : Fin 9) (j : J) :
      ginibreFlatQuadraticLagCoefficient a (T c).rowSite (T c).colSite
        (T d).rowSite (T d).colSite (T c).offset (T d).offset j=
      crossoverRankOneRegularTraceLagCoefficient l a c d j := by
    simp only [hOff,hRow,hCol,ginibreFlatQuadraticLagCoefficient,crossoverRankOneRegularTraceLagCoefficient,t]
  let B (c d : Fin 9) (j : J) := ∑ i : J,((T c).linearLeft i).trace*((T d).linearRight (i+j)).trace
  let h (c : Fin 9) := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
    (ginibreSiteEdgeLabel (t c).colSite (t c).offset) (ginibreSiteEdgeLabel (t c).rowSite 0)*
      crossoverBulkTermScalar a c
  have hSingle : (G₀⁻¹*E).trace=∑ c,∑ d,∑ j : J,(if d=c ∧ j=0 then h c else 0)*B c d j := by
    rw [show (G₀⁻¹*E).trace=_ from trace_shiftedTensorTerms_mixedQuadratic a hA T]
    apply Finset.sum_congr rfl
    intro c _
    have hj (d : Fin 9) :
        (∑ j : J,(if d=c ∧ j=0 then h c else 0)*B c d j)=
          (if d=c then h c*B c d 0 else 0) := by
      split_ifs with hd
      · simp [hd,ite_mul,Finset.sum_ite_eq']
      · simp [hd]
    simp_rw [hj]
    simp [hRow,hCol,hOff,(hFlat c).2.2,h,B,Finset.sum_ite_eq']
  have hCross : ((G₀⁻¹*U)*(G₀⁻¹*W)).trace=∑ c,∑ d,∑ j : J,
      crossoverRankOneRegularTraceLagCoefficient l a c d j*
        (crossoverBulkTermScalar a c*crossoverBulkTermScalar a d)*
        crossoverBulkFlatLeftScalar d*crossoverBulkFlatRightScalar a c*B c d j := by
    rw [show ((G₀⁻¹*U)*(G₀⁻¹*W)).trace=_ from trace_shiftedTensorTerms_crossLinear a hA T]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hCoef,(hFlat c).2.2,(hFlat d).2.2]
    simp only [(hFlat d).1,(hFlat c).2.1,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
    unfold B
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hSingle,hCross,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,← sub_mul]
  change (∑ c : Fin 9,∑ d : Fin 9,∑ j : J,crossoverBulkMixedBaseKernel a c d j*B c d j)=_
  have hStencil (c d : Fin 9) : (∑ j,crossoverBulkMixedBaseKernel a c d j*B c d j)=
      crossoverBulkMixedScalarLag (crossoverBulkMixedStencilKernel (crossoverBulkMixedBaseKernel a c d)
        (L c) (D d) s s) b y := by
    simp only [B,hl,hr]
    exact crossoverBulkMixedScalarLag_finite_stencils_eq _ _ _ _ _ _ _
  simp only [hStencil]
  change _=crossoverBulkMixedScalarLag (fun j ↦
    ∑ c,∑ d,crossoverBulkMixedStencilKernel (crossoverBulkMixedBaseKernel a c d) (L c) (D d) s s j) b y
  unfold crossoverBulkMixedScalarLag
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end NHBandPoisson
