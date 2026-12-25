module

public import NHBandPoisson.CrossoverBulkPhysicalMixedCoefficients

/-! Matrix stencils for the compact contribution. The radial quadratic
term gives a local square and a single neighboring-site trace. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Fin.CommRing Fin.IntCast Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverBulkCompactTraceLag (Y : J→M) (j : J) : ℂ :=
  ∑ i,(Y i*Y (i+j)).trace

theorem ginibreRingScalarDeterminantTerms_linearRight_compact_eq (a : ℂ)
    (R V Y : J→M) (A B : J→Block) (hY : ∀ i,(Y i).IsHermitian) (c : Fin 9) (i : J) :
    let q := ‖a‖^2
    let T := ginibreRingScalarDeterminantTerms a R (fun i ↦ (q:ℂ) • crossoverBulkScalarAngularLinear Y i)
      V (fun i ↦ (-Complex.I) • Y i) A B
    (T c).linearRight i=∑ s,((-Complex.I)*(crossoverBulkCompactTraceStencil q c s:ℂ)) •
      Y (i+Int.cast (crossoverBulkTraceStencilOffset s)) := by
  intro q T
  have hPrev : i+(-1:J)=prev i := by
    apply (finRotate (l+1)).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  have hCast : ∀ s : Fin 3,(Int.cast (crossoverBulkTraceStencilOffset s):J)=![(-1:J),0,1] s := by
    intro s
    fin_cases s <;> simp [crossoverBulkTraceStencilOffset]
  have hp : ((-Complex.I) • Y (prev i))ᴴ=Complex.I • Y (prev i) := by
    rw [Matrix.conjTranspose_smul,(hY _).eq,Complex.star_def,map_neg,Complex.conj_I,neg_neg]
  fin_cases c <;>
    simp [T,ginibreRingScalarDeterminantTerms,crossoverBulkCompactTraceStencil,Fin.sum_univ_three,hCast]
  rw [crossoverBulkScalarAngularLinear,hp,hPrev]
  simp only [← Complex.coe_smul,smul_add,smul_smul,← neg_smul]
  refine (add_comm _ _).trans (congrArg₂ (fun U V : M ↦ U+V) ?_ ?_)
  · exact congrArg (fun z : ℂ ↦ z • Y i) (by ring)
  · exact congrArg (fun z : ℂ ↦ z • Y (prev i)) (by ring)

def crossoverBulkCompactQuadraticStencil (q : ℝ) (Y : J→M) (c : Fin 9) (i : J) : M :=
  ![crossoverBulkScalarRadialQuadratic q Y i,0,0,(-(1/2):ℂ) • Y i^2,
    0,(-(1/2):ℂ) • Y i^2,0,(-(1/2):ℂ) • Y i^2,0] c

def crossoverBulkCompactLocalCoefficient (q : ℝ) (c : Fin 9) : ℂ :=
  ![-(q:ℂ)/9,0,0,-1/2,0,-1/2,0,-1/2,0] c

theorem sum_trace_crossoverBulkScalarRadialQuadratic (q : ℝ) (Y : J→M)
    (hY : ∀ i,(Y i).IsHermitian) :
    (∑ i,(crossoverBulkScalarRadialQuadratic q Y i).trace)=
      (-(q:ℂ)/9)*crossoverBulkCompactTraceLag Y 0-
        (2*(q:ℂ)/9)*crossoverBulkCompactTraceLag Y 1 := by
  have hLinear (i : J) : crossoverBulkScalarAngularLinear Y i=
      (Complex.I/3) • (Y (prev i)-Y i) := by
    rw [crossoverBulkScalarAngularLinear,Matrix.conjTranspose_smul,(hY _).eq,Complex.star_def,
      map_neg,Complex.conj_I,neg_neg]
    rw [smul_add,smul_smul,smul_smul,smul_sub,sub_eq_add_neg,← neg_smul]
    exact congrArg₂ (fun U V : M ↦ U+V)
      (congrArg (fun z : ℂ ↦ z • Y (prev i)) (by ring))
      (congrArg (fun z : ℂ ↦ z • Y i) (by ring))
  have hQuadratic (i : J) : crossoverBulkScalarAngularQuadratic Y i=
      (-(1/6):ℂ) • (Y (prev i)^2+Y i^2) := by
    rw [crossoverBulkScalarAngularQuadratic,Matrix.conjTranspose_smul,Matrix.conjTranspose_pow,
      Matrix.conjTranspose_smul,(hY _).eq,Complex.star_def, map_neg,Complex.conj_I,neg_neg]
    rw [show (starRingEnd ℂ) (1/2)=1/2 by rw [map_div₀, map_one, map_ofNat]]
    simp only [smul_pow,Complex.I_sq,neg_sq,smul_smul,smul_add]
    congr 2 <;> ring
  have hTrace (i : J) : (crossoverBulkScalarRadialQuadratic q Y i).trace=
      (-(q:ℂ)/18)*((Y (prev i)^2).trace+(Y i^2).trace)-
        (2*(q:ℂ)/9)*(Y (prev i)*Y i).trace := by
    rw [crossoverBulkScalarRadialQuadratic,hLinear,hQuadratic,smul_pow]
    simp only [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_add,smul_eq_mul,
      pow_two,Matrix.sub_mul,Matrix.mul_sub]
    rw [Matrix.trace_mul_comm (Y i) (Y (prev i))]
    rw [← pow_two (Complex.I/3),div_pow,Complex.I_sq]
    ring
  simp only [hTrace,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate (l+1)).symm (fun i ↦ (Y i^2).trace)]
  have hLag : (∑ i,(Y (prev i)*Y i).trace)=crossoverBulkCompactTraceLag Y 1 := by
    rw [← Equiv.sum_comp (finRotate (l+1)) (fun i : J ↦ (Y (prev i)*Y i).trace)]
    simp only [Equiv.symm_apply_apply]
    simp only [finRotate_apply,crossoverBulkCompactTraceLag]
  rw [hLag]
  simp only [crossoverBulkCompactTraceLag,add_zero,pow_two]
  ring

theorem sum_trace_crossoverBulkCompactQuadraticStencil (q : ℝ) (Y : J→M)
    (hY : ∀ i,(Y i).IsHermitian) (c : Fin 9) :
    (∑ i,(crossoverBulkCompactQuadraticStencil q Y c i).trace)=
      crossoverBulkCompactLocalCoefficient q c*crossoverBulkCompactTraceLag Y 0-
        (if c=0 then 2*(q:ℂ)/9 else 0)*crossoverBulkCompactTraceLag Y 1 := by
  have hRad := sum_trace_crossoverBulkScalarRadialQuadratic q Y hY
  fin_cases c <;>
    simp [crossoverBulkCompactQuadraticStencil,crossoverBulkCompactLocalCoefficient,hRad,
      Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum,crossoverBulkCompactTraceLag,pow_two] <;> ring

end NHBandPoisson
