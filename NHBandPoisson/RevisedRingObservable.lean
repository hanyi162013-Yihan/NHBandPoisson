module

public import NHBandPoisson.RevisedRingAmbient
public import NHBandPoisson.RevisedRingDirectSum

/-! Polynomial forms of the two physical insertions and their exact
mixed-discriminant representations. This also proves coefficientwise
positivity outside the regular mass window. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedOpen NHBandPoisson.ColumnPoly
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing.Profile

variable {n W : ℕ} [NeZero n] (f : Profile W n)

theorem localMixed_sum (i : Fin n) :
    ∑ k, C (f.localMixed k i) * X k = mixedEntry f.μ f.b i := by
  have he (k : Fin n) : i = k-1 ↔ i+1=k := (eq_sub_iff_add_eq)
  simp [localMixed,delta,he,map_sub,sub_mul,apply_ite C,ite_mul,sum_sub_distrib,mixedEntry]

theorem ambient_pencil (d : Fin n → ℝ) (z : ℝ) :
    linearPencil (fun k ↦ f.ambient (d k) z k) =
      border f.matrix (∑ k, C (d k) * weightedVar f.S k)
        (fun i ↦ -C z * mixedEntry f.μ f.b i) (fun i ↦ -C z * mixedEntry f.μ f.b i) := by
  have h (i : Fin n) : ∑ k, C (-z * f.localMixed k i) * X k =
      -C z * mixedEntry f.μ f.b i := by
    rw [← f.localMixed_sum, mul_sum]
    simp [map_mul,mul_assoc]
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [ambient,linearPencil,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,h]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [weightedVar,map_mul]
    ring
  · rw [matrix,ringMatrix, Matrix.of_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [weightedVar,map_mul]
    ring

def spectralPoly := spectral f.matrix f.diagonal (C f.q) (mixedEntry f.μ f.b)
def markPoly := constrainedDet f.matrix * ∑ i, weightedVar f.S i

theorem spectralPoly_eq (hq : 0 ≤ f.q) :
    (linearPencil f.spectralForms).det = f.spectralPoly := by
  have h := restrictEdges_spectral _ (f.ambient_pencil f.b (Real.sqrt f.q))
  rw [← map_mul, ← sq, Real.sq_sqrt hq] at h
  exact h

theorem markPoly_eq : (linearPencil f.markForms).det = f.markPoly := by
  have h : linearPencil (fun k ↦ f.ambient 1 0 k) =
      border f.matrix (∑ k, weightedVar f.S k) 0 0 := by
    simpa [Pi.zero_def] using f.ambient_pencil (fun _ ↦ 1) 0
  exact restrictEdges_mark _ h

variable {f} (hn : 1 < n) (hm : ∀ i, 0 < f.μ i) (hq : 0 ≤ f.q)

include hn hm hq in
theorem spectralPoly_nonneg : Nonneg f.spectralPoly := by
  rw [← f.spectralPoly_eq hq]
  exact linearPencil_nonneg_real _ (spectralForms_positive hn hm hq)

include hn hm hq in
theorem markPoly_nonneg : Nonneg f.markPoly := by
  rw [← f.markPoly_eq]
  exact linearPencil_nonneg_real _ (markForms_positive hn hm hq)

variable {J : Type*} [Fintype J] [DecidableEq J] (c : J → Fin n) (r : Fin n ⊕ J → Fin n)

include hq in
theorem spectralMoment :
    determinantMoment (directSumForms Adjacent
      (fun k ↦ Complex.ofRealHom.mapMatrix (f.spectralForms k)) c ∘ r) =
      Complex.ofReal (factorialProduct (rowDegree r) * factorialProduct (rowDegree c) *
        functional Adjacent (rowDegree r) (rowDegree c) (fun _ ↦ 1) f.spectralPoly) := by
  apply directSum_moment
  rw [← map_linearPencil, ← RingHom.map_det,f.spectralPoly_eq hq]

theorem markMoment (f : Profile W n) :
    determinantMoment (directSumForms Adjacent
      (fun k ↦ Complex.ofRealHom.mapMatrix (f.markForms k)) c ∘ r) =
      Complex.ofReal (factorialProduct (rowDegree r) * factorialProduct (rowDegree c) *
        functional Adjacent (rowDegree r) (rowDegree c) (fun _ ↦ 1) f.markPoly) := by
  apply directSum_moment
  rw [← map_linearPencil, ← RingHom.map_det,f.markPoly_eq]

end NHBandPoisson.RevisedRing.Profile
