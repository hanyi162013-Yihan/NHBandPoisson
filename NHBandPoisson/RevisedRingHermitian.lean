module

public import NHBandPoisson.RevisedRingObservable
public import NHBandPoisson.RevisedRingIncidence

/-! Complex Hermitian forms before the cyclic quotient. An arbitrary
addition to the spectral variance permits extracting the marked cofactor
and the spectral determinant from a single identity. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedOpen
open scoped ComplexConjugate Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem map_spectral (f : R →+* S) (K : Square R n) (p q : R) (g : Fin n → R) :
    f (spectral K p q g) = spectral (f.mapMatrix K) (f p) (f q) (f ∘ g) := by
  let F := Polynomial.mapRingHom f
  have hp : F.mapMatrix (pencil K) = pencil (f.mapMatrix K) := by
    ext i j
    simp [F]
  have hD : f (constrainedDet K) = constrainedDet (f.mapMatrix K) := by
    rw [constrainedDet,constrainedDet, ← hp, ← RingHom.map_det]
    exact (Polynomial.coeff_map f 1).symm
  have hA (i j : Fin n) : f (constrainedAdj K i j) = constrainedAdj (f.mapMatrix K) i j := by
    rw [constrainedAdj,constrainedAdj, ← hp, ← RingHom.map_adjugate]
    exact (Polynomial.coeff_map f 1).symm
  simp only [spectral_eq,mixed,map_sub,map_mul,hD,map_sum,hA,Function.comp_apply]

namespace Profile

variable {W : ℕ} [NeZero n] (f : Profile W n)

def complexEdge (k : Fin n) : Square ℂ n :=
  Matrix.of fun i j ↦ ((f.S k : ℂ) * entry (f.blocks k) k i j)

def complexForms (z : ℂ) (y : ℝ) (k : Fin n) : Square ℂ (n+1) :=
  border (f.complexEdge k) ((f.S k : ℂ) * ((f.b k : ℂ)+y))
    (fun i ↦ -conj z * f.localMixed k i) (fun i ↦ -z * f.localMixed k i)

def perturbedPoly (y : ℝ) := f.spectralPoly + C y * f.markPoly

theorem complex_pencil (z : ℂ) (y : ℝ) :
    let F : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.map Complex.ofRealHom
    linearPencil (f.complexForms z y) =
      border (F.mapMatrix f.matrix) (F (f.diagonal + C y * ∑ i, weightedVar f.S i))
        (fun i ↦ -C (conj z) * F (mixedEntry f.μ f.b i))
        (fun i ↦ -C z * F (mixedEntry f.μ f.b i)) := by
  intro F
  have h (i : Fin n) (z : ℂ) : ∑ k, C (-z * f.localMixed k i) * X k =
      -C z * F (mixedEntry f.μ f.b i) := by
    rw [← f.localMixed_sum]
    simp [F,mul_sum,mul_assoc]
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [complexForms,linearPencil,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,h]
  · rw [diagonal, mul_sum,← sum_add_distrib,map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [F,map_add,map_mul,weightedVar,map_C,map_X,Complex.ofRealHom_eq_coe]
    ring
  · simp only [complexEdge,Matrix.of_apply,matrix,ringMatrix, weightedVar,
      RingHom.mapMatrix_apply,Matrix.map_apply,map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [F,map_mul,map_C,map_X,Complex.ofRealHom_eq_coe]
    ring

theorem complex_det {n : ℕ} (f : Profile W (n+1)) (z : ℂ) (hz : f.q = ‖z‖^2) (y : ℝ) :
    (linearPencil (pullSites ∘ f.complexForms z y)).det =
      MvPolynomial.map Complex.ofRealHom (f.perturbedPoly y) := by
  let F : MvPolynomial (Fin (n+1)) ℝ →+* MvPolynomial (Fin (n+1)) ℂ :=
    MvPolynomial.map Complex.ofRealHom
  have hq : C (conj z) * C z = F (C f.q) := by
    rw [mul_comm,← map_mul,Complex.mul_conj',hz]
    simp [F]
  rw [linearPencil_pullSites,pullSites_det,complex_pencil,spectral_symmetric,hq]
  refine (map_spectral F f.matrix (f.diagonal + C y * ∑ i, weightedVar f.S i) (C f.q)
    (mixedEntry f.μ f.b)).symm.trans ?_
  apply congrArg F
  unfold perturbedPoly spectralPoly markPoly
  rw [spectral_eq,spectral_eq]
  ring

end Profile
end NHBandPoisson.RevisedRing
