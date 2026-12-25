module

public import NHBandPoisson.RevisedOpenThreshold
public import NHBandPoisson.RevisedRingForms

/-! The open-path Hermitian pencil before extracting its coefficients.
The conjugate off-diagonal entries give exactly the factor q in (C.6). -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen.Fiber

variable {n : ℕ}

def localMixed (f : Fiber n) (A : Finset (Fin (n+1))) (k : Fin (n+1)) (e : Fin n) : ℝ :=
  (if k=e.castSucc then if e.castSucc∈A then f.μ e.succ * f.b e.castSucc else 0 else 0) -
  (if k=e.succ then if e.succ∈A then f.μ e.castSucc * f.b e.succ else 0 else 0)

def edgeEntry (f : Fiber n) (k : Fin (n+1)) (e d : Fin n) :=
  f.S k * (pathBlocks f.p f.s f.x f.t f.q k).entry k (center e) (center d)

def hermitian (f : Fiber n) (A : Finset (Fin (n+1))) (z : ℂ)
    (d : Fin (n+1) → ℝ) (k : Fin (n+1)) :=
  border (Matrix.of (fun e g ↦ (f.edgeEntry k e g:ℂ))) ((f.S k * d k:ℝ):ℂ)
    (fun i ↦ -conj z * f.localMixed A k i) (fun i ↦ -z * f.localMixed A k i)

def spectralPoly (f : Fiber n) (A : Finset (Fin (n+1))) :=
  (spectralPencil f.matrix A (weightedVar f.S) f.b f.q (mixedEntry A f.μ f.b)).det

def markedPoly (f : Fiber n) (b : Fin (n+1)) := weightedVar f.S b * f.matrix.det

def masked (f : Fiber n) (A : Finset (Fin (n+1))) (k : Fin (n+1)) :=
  if k∈A then f.b k else 0

theorem localMixed_sum (f : Fiber n) (A : Finset (Fin (n+1))) (e : Fin n) :
    ∑ k, C (f.localMixed A k e) * X k = mixedEntry A f.μ f.b e := by
  simp only [localMixed,map_sub,sub_mul,sum_sub_distrib]
  by_cases h : e.castSucc∈A <;> by_cases h' : e.succ∈A <;>
    simp [h,h',mixedEntry,cut,apply_ite C,ite_mul]

theorem hermitian_pencil (f : Fiber n) (A : Finset (Fin (n+1))) (z : ℂ)
    (d : Fin (n+1) → ℝ) :
    let F : MvPolynomial (Fin (n+1)) ℝ →+* MvPolynomial (Fin (n+1)) ℂ := MvPolynomial.map Complex.ofRealHom
    linearPencil (f.hermitian A z d) =
      border (F.mapMatrix f.matrix) (F (∑ i, C (d i)*weightedVar f.S i))
        (fun i ↦ -C (conj z) * F (mixedEntry A f.μ f.b i))
        (fun i ↦ -C z * F (mixedEntry A f.μ f.b i)) := by
  intro F
  have h (i : Fin n) (z : ℂ) :
      ∑ k,C (-z*f.localMixed A k i)*X k = -C z * F (mixedEntry A f.μ f.b i) := by
    rw [← f.localMixed_sum]
    simp [F,mul_sum,mul_assoc]
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [hermitian,linearPencil,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,h]
  · rw [map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [F,map_mul,weightedVar,map_C,map_X,Complex.ofRealHom_eq_coe,Complex.ofReal_mul]
    ring
  · simp only [edgeEntry,matrix,edgeMatrix_eq,fullMatrix,Matrix.submatrix_apply,
      Matrix.of_apply,weightedVar,RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [F,map_mul,map_C,map_X,Complex.ofRealHom_eq_coe,Complex.ofReal_mul]
    ring

theorem hermitian_spectral (f : Fiber n) (A : Finset (Fin (n+1))) (z : ℂ) (hz : f.q=‖z‖^2) :
    (linearPencil (f.hermitian A z (f.masked A))).det=
      MvPolynomial.map Complex.ofRealHom (f.spectralPoly A) := by
  let F : MvPolynomial (Fin (n+1)) ℝ →+* MvPolynomial (Fin (n+1)) ℂ :=
    MvPolynomial.map Complex.ofRealHom
  have hq : C (conj z)*C z=F (C f.q) := by
    rw [mul_comm,← map_mul,Complex.mul_conj',hz]
    simp [F]
  have hd : ∑ i, C (f.masked A i)*weightedVar f.S i=spectralDiagonal A (weightedVar f.S) f.b := by
    unfold spectralDiagonal
    rw [← Finset.univ_inter A, ← Finset.filter_mem_eq_inter,Finset.sum_filter]
    simp [masked,apply_ite C,ite_mul]
  rw [hermitian_pencil,border_mixed,hq,hd,spectralPoly,spectralPencil,border_mixed,mul_one]
  change _=F _
  rw [map_sub,map_mul,map_mul,RingHom.map_det]
  congr 2
  simp only [quadraticAdj,map_sum,map_mul,← RingHom.map_adjugate]
  rfl

theorem hermitian_marked (f : Fiber n) (z : ℂ) (b : Fin (n+1)) :
    (linearPencil (f.hermitian ∅ z (fun k ↦ if k=b then 1 else 0))).det=
      MvPolynomial.map Complex.ofRealHom (f.markedPoly b) := by
  rw [hermitian_pencil,border_mixed,markedPoly,map_mul,RingHom.map_det]
  simp [mixedEntry,cut,quadraticAdj,apply_ite C,ite_mul]

end NHBandPoisson.RevisedOpen.Fiber
