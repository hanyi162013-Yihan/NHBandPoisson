module

public import NHBandPoisson.RevisedOpenSite

/-! The extra amplitude slot and both mixed corners of the longitudinal
Hermitian form, with the factor 3W divided by the surviving row count. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def longitudinal (f : Fiber n) (A : Finset (Fin (n+1))) (j : Insertion n) (z : ℂ) :=
  f.hermitian (selected A j) z (fun k ↦ f.masked (selected A j) k+variance j k)

theorem longitudinal_det (W : ℕ) (A : Finset (Fin (n+1))) (j : Insertion n) (ω : Position n) :
    (linearPencil (longitudinal (raw W ω) A j ω.1)).det=
      MvPolynomial.map Complex.ofRealHom (poly W A j ω) := by
  cases j with
  | none =>
    simp only [poly,longitudinal,selected,variance,reduceCtorEq,ite_false,add_zero]
    exact Fiber.hermitian_spectral _ _ _ rfl
  | some b =>
    simp only [poly,longitudinal,selected,variance,Option.some.injEq,Fiber.masked,
      notMem_empty,ite_false,zero_add,eq_comm (a:=b)]
    exact Fiber.hermitian_marked _ _ _

variable (a : Fin W) (hμ : ∀ i,0<μ i) (s : Finset (Site W (n+1))) (z : ℂ)
  (A : Finset (Fin (n+1))) (j : Insertion n)

include hμ

theorem site_scale (k : Fin (n+1)) :
    let f := siteFiber μ s z
    ((survivingBlockRows s k).card:ℂ)⁻¹ * (scaleRow W μ k * conj (scaleRow W μ k))=
      (f.S k * f.b k:ℝ) := by
  intro f
  have h : Model f := site_model hμ s z
  have ha : f.a k=(survivingBlockRows s k).card := site_rows _ _ _ _
  rw [scaleRow_square W hμ,Fiber.b,Fiber.t,beta_rows,h.center,ha]
  have hm : f.μ k=μ k := rfl
  have hw : f.W=W := rfl
  rw [hw,hm,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul]
  congr 1
  have hs := (h.toRowData.S_pos k).ne'
  rw [div_eq_mul_inv (3 * (W:ℝ) * _)]
  field_simp

theorem longitudinal_eq (k : Fin (n+1)) :
    let f := siteFiber μ s z
    let u := bondSignal a z μ A j k
    bondBase a μ j k + ((survivingBlockRows s k).card:ℂ)⁻¹ • vecMulVec u (fun i ↦ conj (u i))=
      longitudinal f A j z k := by
  intro f u
  have h : Model f := site_model hμ s z
  have hw : ((survivingBlockRows s k).card:ℂ)⁻¹ * (scaleRow W μ k * conj (scaleRow W μ k))=
      (f.S k:ℂ) * f.b k := by rw [← Complex.ofReal_mul]; exact site_scale hμ s z k
  have hm : f.masked (selected A j) k=f.b k*mask (selected A j) k^2 := by
    by_cases h : k∈selected A j <;> simp [Fiber.masked,mask,h]
  have hs : openPathMassNeighborhood μ k=f.S k := rfl
  have hb : openKernelNeighborMass (alignedVector a μ) k=f.S k := aligned_neighborhood a hμ k
  have hq : (f.q:ℂ)=z*conj z :=
    (Complex.ofReal_pow ‖z‖ 2).trans (Complex.mul_conj' z).symm
  ext e d
  cases e using Fin.cases <;> cases d using Fin.cases <;>
    simp only [bondBase,u,bondSignal,longitudinal,Fiber.hermitian,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,border,Matrix.of_apply,Fin.cons_zero,
      Fin.cons_succ,bondMean,map_mul,Complex.conj_ofReal,Pi.zero_apply,zero_add,hs]
  · rw [hm]
    push_cast
    rw [mul_add (f.S k:ℂ),← mul_assoc (f.S k:ℂ),← hw]
    ring
  · rw [mixed_axes h]
    simp only [openCofactorBondMean,site_signed a hμ s z,Complex.conj_ofReal]
    push_cast
    rw [← hw]
    unfold f
    ring
  · rw [mixed_axes h]
    simp only [openCofactorBondMean,site_signed a hμ s z]
    push_cast
    rw [← hw]
    unfold f
    ring
  · rename_i e d
    have he : openCofactorBondMoment a μ k (f.q*f.b k) e d=(f.edgeEntry k e d:ℂ) :=
      site_edge a hμ s z k e d
    rw [← he,openCofactorBondMoment_eq_centered_add a μ k (f.q*f.b k),hb]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.star_apply,Complex.star_def,Complex.ofReal_mul,hq]
    rw [← mul_assoc (f.S k:ℂ),mul_right_comm (f.S k:ℂ),← hw]
    ring

end NHBandPoisson.RevisedOpen
