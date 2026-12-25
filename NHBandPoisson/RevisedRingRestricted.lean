module

public import NHBandPoisson.RevisedRingConstraint
public import NHBandPoisson.RevisedRingInsertion

/-! The bordered determinant on a ring is the ordinary determinant on
the subspace where the increments sum to zero. This works also for
the Hermitian realization with conjugate off-diagonal entries. -/

@[expose] public noncomputable section

open Matrix Polynomial Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R : Type*} [CommRing R] {B : Type*} [Fintype B]

def sumDirection (n : ℕ) : Fin (n+1) → R := Fin.cons 0 (fun _ ↦ 1)

theorem rankPencil_border (K : Square R n) (p : R) (u v : Fin n → R) :
    rankPencil (border K p u v) (sumDirection n) =
      border (pencil K) (C p) (C ∘ u) (C ∘ v) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [rankPencil,vecMulVec_apply,border,sumDirection]

theorem spectral_symmetric (K : Square R n) (p z w : R) (g : Fin n → R) :
    (rankPencil (border K p (fun i ↦ -z * g i) (fun i ↦ -w * g i)) (sumDirection n)).det.coeff 1 =
      spectral K p (z*w) g := by
  rw [rankPencil_border,spectral]
  simp only [Function.comp_def,map_mul,map_neg]
  rw [border_mixed,border_mixed,mul_one]

theorem constrained_mark (K : Square R n) (p : R) :
    (rankPencil (border K p 0 0) (sumDirection n)).det.coeff 1 = constrainedDet K * p := by
  have h₀ : (C ∘ (0 : Fin n → R)) = 0 := funext fun _ ↦ map_zero _
  rw [rankPencil_border,h₀,border_mark,coeff_C_mul,constrainedDet,mul_comm]

variable [NeZero n]

def restrictEdges (M : Square R (n+1)) : Square R n :=
  compress (0 : Fin n).succ (sumDirection n) M

theorem restrictEdges_positive {M : Square ℝ (n+1)} (hM : M.PosSemidef) :
    (restrictEdges M).PosSemidef := compress_positive _ _ hM

theorem restrictEdges_det (H : B → Square R (n+1)) :
    (linearPencil (restrictEdges ∘ H)).det =
      (rankPencil (linearPencil H) (sumDirection n)).det.coeff 1 := by
  have he : MvPolynomial.C (σ := B) ∘ (sumDirection n : Fin (n+1) → R) =
      sumDirection n := by
    funext i
    cases i using Fin.cases <;> simp [sumDirection]
  rw [← he]
  exact linearPencil_compress_det (i := (0 : Fin n).succ)
    (v := sumDirection n) (by simp only [sumDirection,Fin.cons_succ]) H

theorem restrictEdges_spectral (H : B → Square R (n+1))
    {K : Square (MvPolynomial B R) n} {p z w : MvPolynomial B R}
    {g : Fin n → MvPolynomial B R}
    (hH : linearPencil H = border K p (fun i ↦ -z * g i) (fun i ↦ -w * g i)) :
    (linearPencil (restrictEdges ∘ H)).det = spectral K p (z*w) g := by
  rw [restrictEdges_det,hH,spectral_symmetric]

theorem restrictEdges_mark (H : B → Square R (n+1))
    {K : Square (MvPolynomial B R) n} {p : MvPolynomial B R}
    (hH : linearPencil H = border K p 0 0) :
    (linearPencil (restrictEdges ∘ H)).det = constrainedDet K * p := by
  rw [restrictEdges_det,hH,constrained_mark]

end NHBandPoisson.RevisedRing
