module

public import NHBandPoisson.CrossoverArcWeightedEulerSite
public import NHBandPoisson.CrossoverRankOneMixedCanonicalBridge

/-! Physical height gauges and the two fixed border renormalizations
reduce to the weighted Euler site determinant. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped ComplexConjugate

namespace NHBandPoisson

private theorem arcDet_fromBlocks_scale_border {I N : Type*}
    [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (A : Matrix I I ℂ) (P : Matrix I N ℂ) (W : Matrix N I ℂ) (B C : Matrix N N ℂ) :
    (Matrix.fromBlocks A (P*B) (C*W) (0:Matrix N N ℂ)).det=
      (B.det*C.det)*(Matrix.fromBlocks A P W (0:Matrix N N ℂ)).det := by
  let L := Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 C
  let R := Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 B
  have h : L*Matrix.fromBlocks A P W (0:Matrix N N ℂ)*R=
      Matrix.fromBlocks A (P*B) (C*W) (0:Matrix N N ℂ) := by
    simp [L,R,Matrix.fromBlocks_multiply]
  rw [← h,Matrix.det_mul,Matrix.det_mul]
  simp only [L,R,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  ring

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => J⊕J
local notation "N" => Unit⊕Unit

def crossoverArcWeightedEulerGaugeBorder (r s δ α β γ ξ : ℂ)
    (p q g h k : J→ℂ) : Matrix (S⊕N) (S⊕N) ℂ :=
  let U := (-δ*r) • crossoverArcForwardCausalOuter (fun i ↦ g i*h i) (fun i ↦ q i/k i)
  let V := (-δ*s) • crossoverArcForwardCausalOuter k (fun i ↦ conj (g i)*p i/h i)
  let A := Matrix.fromBlocks (1:M) U V (1:M)
  let P := crossoverPairedNormalColumns (fun i ↦ α*(g i*h i)) (fun i ↦ β*k i)
  let E : Matrix N S ℂ := Matrix.fromBlocks
    (Matrix.of (fun _ i ↦ γ*(-δ*(conj (g i)*p i))/h i):Matrix Unit J ℂ) 0 0
    (Matrix.of (fun _ i ↦ ξ*(-δ*q i)/k i):Matrix Unit J ℂ)
  Matrix.fromBlocks A P E 0

set_option maxHeartbeats 4200000 in
theorem det_crossoverArcWeightedEulerGaugeBorder (r s δ α β γ ξ : ℂ)
    (p q g h k : J→ℂ) (hh : ∀ i,h i≠0) (hk : ∀ i,k i≠0) :
    (crossoverArcWeightedEulerGaugeBorder r s δ α β γ ξ p q g h k).det=
      (α*β*γ*ξ)*(crossoverArcWeightedEulerSiteBorder r s δ p q g).det := by
  let d : S→ℂ := Sum.elim h k
  let L := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  let R := Matrix.diagonal d
  let P₁ := Matrix.diagonal (Sum.elim (fun _ : Unit ↦ α) (fun _ : Unit ↦ β))
  let E₁ := Matrix.diagonal (Sum.elim (fun _ : Unit ↦ γ) (fun _ : Unit ↦ ξ))
  let U₀ := (-δ*r) • crossoverArcForwardCausalOuter g q
  let V₀ := (-δ*s) • crossoverArcForwardCausalOuter (fun _ ↦ 1) (fun i ↦ conj (g i)*p i)
  let A₀ := Matrix.fromBlocks (1:M) U₀ V₀ (1:M)
  let P₀ := crossoverPairedNormalColumns g (fun _ ↦ 1)
  let E₀ : Matrix N S ℂ := Matrix.fromBlocks
    (Matrix.of (fun _ i ↦ -δ*(conj (g i)*p i)):Matrix Unit J ℂ) 0 0 (Matrix.of (fun _ i ↦ -δ*q i))
  let U := (-δ*r) • crossoverArcForwardCausalOuter (fun i ↦ g i*h i) (fun i ↦ q i/k i)
  let V := (-δ*s) • crossoverArcForwardCausalOuter k (fun i ↦ conj (g i)*p i/h i)
  let A := Matrix.fromBlocks (1:M) U V (1:M)
  let P := crossoverPairedNormalColumns (fun i ↦ α*(g i*h i)) (fun i ↦ β*k i)
  let E : Matrix N S ℂ := Matrix.fromBlocks
    (Matrix.of (fun _ i ↦ γ*(-δ*(conj (g i)*p i))/h i):Matrix Unit J ℂ) 0 0
    (Matrix.of (fun _ i ↦ ξ*(-δ*q i)/k i))
  have hd (i : S) : d i≠0 := by cases i with | inl i => exact hh i | inr i => exact hk i
  have hGauge : L.det*R.det=1 := by
    rw [show L.det*R.det=(L*R).det by rw [Matrix.det_mul]]
    have h : L*R=1 := by
      simp only [L,R,Matrix.diagonal_mul_diagonal,inv_mul_cancel₀ (hd _),Matrix.diagonal_one]
    rw [h,Matrix.det_one]
  have hA : L*A*R=A₀ := by
    ext (i|i) (j|j) <;>
      simp only [A,A₀,U,V,U₀,V₀,L,R,d,Matrix.mul_diagonal,Matrix.diagonal_mul,Sum.elim_inl,Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply,smul_eq_mul,crossoverArcForwardCausalOuter]
    · by_cases hij : i=j
      · subst j
        simp [hh]
      · simp [hij]
    · field_simp [hh i,hk j]
    · field_simp [hk i,hh j]
    · by_cases hij : i=j
      · subst j
        simp [hk]
      · simp [hij]
  have hP : L*P=P₀*P₁ := by
    ext (i|i) (j|j) <;> simp [L,P,P₀,P₁,d,Matrix.diagonal_mul,Matrix.mul_diagonal,crossoverPairedNormalColumns] <;>
      field_simp [hh,hk] <;> ring
  have hE : E*R=E₁*E₀ := by
    ext (i|i) (j|j) <;> simp [E,R,E₀,E₁,d,Matrix.diagonal_mul,Matrix.mul_diagonal] <;> field_simp [hh,hk]
  have h := congrArg (Polynomial.eval 0) (crossoverBorderedSourcePolynomial_gauge L R A (0:Matrix S S ℂ) P E)
  rw [hA,hP,hE,hGauge,Polynomial.C_1,one_mul] at h
  simp only [eval_crossoverBorderedSourcePolynomial,zero_smul,add_zero] at h
  change (Matrix.fromBlocks A P E (0:Matrix N N ℂ)).det= (α*β*γ*ξ)*(Matrix.fromBlocks A₀ P₀ E₀ (0:Matrix N N ℂ)).det
  rw [← h,arcDet_fromBlocks_scale_border]
  simp only [P₁,E₁,Matrix.det_diagonal,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,mul_assoc]

end NHBandPoisson
