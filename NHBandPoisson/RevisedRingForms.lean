module

public import NHBandPoisson.RevisedRingGenerating
public import NHBandPoisson.RevisedOpenForms

/-! The local spectral blocks in (2.8), including the inserted coordinate.
Each form is the sum of four positive rank-one terms, so the determinant
of the pencil has nonnegative coefficients without a regularity cutoff. -/

@[expose] public noncomputable section

open Matrix MvPolynomial NHBandPoisson.RevisedOpen
open scoped ComplexOrder MatrixOrder

namespace NHBandPoisson.RevisedRing

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem map_linearPencil {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : B → Matrix I I R) :
    (MvPolynomial.map f).mapMatrix (linearPencil A) = linearPencil (fun b ↦ f.mapMatrix (A b)) := by
  ext i j : 1
  simp [linearPencil]

theorem linearPencil_nonneg_real (A : B → Matrix I I ℝ) (hA : ∀ b, (A b).PosSemidef) :
    ColumnPoly.Nonneg (linearPencil A).det := by
  have hp (b : B) : (Complex.ofRealHom.mapMatrix (A b)).PosSemidef := by
    obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA b).nonneg
    change A b = Mᴴ * M at hM
    have he : Complex.ofRealHom.mapMatrix (Mᴴ) = (Complex.ofRealHom.mapMatrix M)ᴴ := by
      ext i j
      simp
    rw [hM, map_mul, he]
    exact posSemidef_conjTranspose_mul_self _
  intro d
  have h := (linearPencil_coeff_nonneg _ hp d).1
  rw [← map_linearPencil, ← RingHom.map_det, coeff_map] at h
  simpa using h

def spectralBlock (p s β z x : ℝ) (u v w : I → ℝ) : Matrix I I ℝ :=
  let B := edgeBlock p s (z^2 * β)
  Matrix.of fun i j ↦
    B.a * u i * u j + B.b * (u i * v j + v i * u j) + B.c * v i * v j +
    β * x^2 * w i * w j - z * β * x *
      ((-p * u i + s * v i) * w j + w i * (-p * u j + s * v j))

omit [DecidableEq I] in
theorem spectralBlock_positive {p s β : ℝ} (z x : ℝ) (u v w : I → ℝ)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : p+s ≤ 1) (hβ : 0 ≤ β) :
    (spectralBlock p s β z x u v w).PosSemidef := by
  let r i := x * w i - z * (-p * u i + s * v i)
  have he : spectralBlock p s β z x u v w =
      (p * (1 - (p+s))) • vecMulVec u u + (s * (1 - (p+s))) • vecMulVec v v +
      (p*s) • vecMulVec (u+v) (u+v) + β • vecMulVec r r := by
    ext i j
    simp only [spectralBlock,edgeBlock,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      vecMulVec_apply,Pi.add_apply,smul_eq_mul,r]
    ring
  have h (a : I → ℝ) : (vecMulVec a a).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star a
  rw [he]
  have h₀ := sub_nonneg.mpr hps
  exact ((((h u).smul (mul_nonneg hp h₀)).add ((h v).smul (mul_nonneg hs h₀))).add
    ((h (u+v)).smul (mul_nonneg hp hs))).add ((h r).smul hβ)

end NHBandPoisson.RevisedRing
