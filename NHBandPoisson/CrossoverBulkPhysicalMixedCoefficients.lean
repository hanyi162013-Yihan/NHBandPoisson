module

public import NHBandPoisson.CrossoverBulkExtensiveQuadratic
public import NHBandPoisson.GinibreHermitianFrobeniusPairing

/-! The positive and angular linear stencil traces reduce to real
traces of local increments and their two neighbors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverBulkFrameTrace (x : X) : ℝ := ∑ s : F,(x.1 s)/2

theorem trace_ginibreFrameLinearPart_eq_crossoverBulkFrameTrace (x : X) :
    (ginibreFrameLinearPart x).trace=(crossoverBulkFrameTrace x:ℂ) := by
  rw [ginibreFrameLinearPart,Matrix.trace_add,Matrix.trace_diagonal]
  have hS : (ginibreFrameShear x).trace=0 := by
    simp only [Matrix.trace,Matrix.diag,ginibreFrameShear_diag,Finset.sum_const_zero]
  rw [hS,zero_add,← Complex.ofReal_sum]
  rfl

private theorem trace_crossoverBulkPhysicalSpecialLinear (x y : X) :
    let a : ℂ := crossoverBulkFrameTrace x
    let b : ℂ := crossoverBulkFrameTrace y
    (crossoverBulkPhysicalSpecialLinear x y).map Matrix.trace =
      ⟨(-1/9:ℂ)*a+(-2/9:ℂ)*b,(-2/9:ℂ)*a+(-4/9:ℂ)*b,
        (4/27:ℂ)*a+(2/27:ℂ)*b,(-1/27:ℂ)*a+(4/27:ℂ)*b,
        (-1/27:ℂ)*a+(4/27:ℂ)*b,(-2/27:ℂ)*a+(8/27:ℂ)*b⟩ := by
  intro a b
  rw [crossoverBulkPhysicalSpecialLinear_eq]
  simp only [ginibreSpecialLinearFrameBlocks,ginibreSpecialLinearFormula,GinibreSpecialLinearBlocks.map,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,Matrix.trace_conjTranspose,
    trace_ginibreFrameLinearPart_eq_crossoverBulkFrameTrace,star_neg,Complex.star_def,Complex.conj_ofReal,
    smul_eq_mul,a,b]
  congr 1 <;> ring

/-- Coefficients at predecessor, current site and successor. -/
def crossoverBulkPositiveTraceStencil (c : Fin 9) : Fin 3→ℝ :=
  ![![0,0,0],![-1/9,-2/9,0],![-2/9,-4/9,0],![0,-1/9,-2/9],
    ![-2/9,-4/9,0],![0,4/27,2/27],![-2/27,8/27,0],![0,-1/27,4/27],![-1/27,4/27,0]] c

def crossoverBulkCompactTraceStencil (q : ℝ) (c : Fin 9) : Fin 3→ℝ :=
  ![![-q/3,q/3,0],![0,0,0],![0,0,0],![0,1,0],
    ![0,0,0],![0,1,0],![0,0,0],![0,1,0],![0,0,0]] c

def crossoverBulkTraceStencilOffset (s : Fin 3) : ℤ := (s.val:ℤ)-1

theorem ginibreRingScalarDeterminantTerms_trace_linearLeft (a : ℂ)
    (R R₁ V V₁ : J→M) (A : J→Block) (x : J→X) (c : Fin 9) (i : J) :
    let B (j : J) := crossoverBulkPhysicalSpecialLinear (x (prev j)) (x j)
    let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
    ((T c).linearLeft i).trace=((∑ s,crossoverBulkPositiveTraceStencil c s*
      crossoverBulkFrameTrace (x (i+Int.cast (crossoverBulkTraceStencilOffset s)))):ℝ) := by
  intro B T
  have hPrev : i+(-1:J)=prev i := by
    apply (finRotate (l+1)).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  have hNext : i+1=next i := (finRotate_apply i).symm
  have h₁ := trace_crossoverBulkPhysicalSpecialLinear (x (prev i)) (x i)
  have h₂ := trace_crossoverBulkPhysicalSpecialLinear (x (prev (next i))) (x (next i))
  dsimp only at h₁ h₂
  have hRead₁ : (B i).map Matrix.trace=_ := h₁
  have hRead₂ : (B (next i)).map Matrix.trace=_ := h₂
  simp only [Equiv.symm_apply_apply] at hRead₂
  have hL₁ := congrArg GinibreSpecialLinearBlocks.leftMean hRead₁
  have hR₁ := congrArg GinibreSpecialLinearBlocks.rightMean hRead₁
  have hB₁ := congrArg GinibreSpecialLinearBlocks.bottomLeft hRead₁
  have hB₂ := congrArg GinibreSpecialLinearBlocks.bottomRight hRead₁
  have hL₂ := congrArg GinibreSpecialLinearBlocks.leftMean hRead₂
  have hT₁ := congrArg GinibreSpecialLinearBlocks.topLeft hRead₂
  have hT₂ := congrArg GinibreSpecialLinearBlocks.topRight hRead₂
  simp only [GinibreSpecialLinearBlocks.map] at hL₁ hR₁ hB₁ hB₂ hL₂ hT₁ hT₂
  simp only [← hPrev,← hNext] at hL₁ hR₁ hB₁ hB₂ hL₂ hT₁ hT₂
  have hCast : ∀ s : Fin 3,(Int.cast (crossoverBulkTraceStencilOffset s):J)=![(-1:J),0,1] s := by
    intro s
    fin_cases s <;> simp [crossoverBulkTraceStencilOffset]
  fin_cases c <;>
    simp [T,ginibreRingScalarDeterminantTerms,crossoverBulkPositiveTraceStencil,Fin.sum_univ_three,
      hCast,hL₁,hR₁,hB₁,hB₂,hL₂,hT₁,hT₂]

theorem ginibreRingScalarDeterminantTerms_trace_linearRight_compact (a : ℂ)
    (R V Y : J→M) (A B : J→Block) (hY : ∀ i,(Y i).IsHermitian) (c : Fin 9) (i : J) :
    let q := ‖a‖^2
    let T := ginibreRingScalarDeterminantTerms a R (fun i ↦ (q:ℂ) • crossoverBulkScalarAngularLinear Y i)
      V (fun i ↦ (-Complex.I) • Y i) A B
    ((T c).linearRight i).trace=(-Complex.I)*((∑ s,crossoverBulkCompactTraceStencil q c s*
      (Y (i+Int.cast (crossoverBulkTraceStencilOffset s))).trace.re):ℝ) := by
  intro q T
  have hCast : ∀ s : Fin 3,(Int.cast (crossoverBulkTraceStencilOffset s):J)=![(-1:J),0,1] s := by
    intro s
    fin_cases s <;> simp [crossoverBulkTraceStencilOffset]
  let t (j : J) := (Y j).trace.re
  have hy (j : J) : (Y j).trace=(t j:ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,ginibreHermitian_trace_im_eq_zero _ (hY j)]
  change ((T c).linearRight i).trace=(-Complex.I)*
    ((∑ s,crossoverBulkCompactTraceStencil q c s*t (i+Int.cast (crossoverBulkTraceStencilOffset s))):ℝ)
  fin_cases c <;>
    simp [T,ginibreRingScalarDeterminantTerms,crossoverBulkCompactTraceStencil,Fin.sum_univ_three,
      hCast,crossoverBulkScalarAngularLinear,hy,smul_eq_mul]
  simp only [sub_eq_add_neg]
  ring

end NHBandPoisson
