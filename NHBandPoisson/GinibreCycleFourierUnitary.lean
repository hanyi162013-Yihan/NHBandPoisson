module

public import NHBandPoisson.GinibreCycleFourierCompression
public import NHBandPoisson.UnitaryHaarSymmetries

/-! The normalized cycle Fourier matrix is unitary and isolates the constant mode. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem conjTranspose_mul_ginibreCycleFourierMatrix {l : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (l+1)) :
    (ginibreCycleFourierMatrix (l+1) ζ)ᴴ*ginibreCycleFourierMatrix (l+1) ζ =
      ((l+1:ℕ):ℂ) • (1 : Matrix (Fin (l+1)) (Fin (l+1)) ℂ) := by
  let F := ginibreCycleFourierMatrix (l+1) ζ
  have hζ₀ : ζ≠0 := (hζ.isUnit (Nat.succ_ne_zero _)).ne_zero
  have hζ₁ : ‖ζ‖=1 := hζ.norm'_eq_one (Nat.succ_ne_zero _)
  have hInv (a : ℕ) : star (ζ^a)=(ζ^a)⁻¹ := by
    rw [Complex.star_def,Complex.inv_eq_conj (by rw [norm_pow,hζ₁,one_pow])]
  have hEntry (i j : Fin (l+1)) : F i j=(ζ^(j:ℕ))^(i:ℕ) := by
    unfold F ginibreCycleFourierMatrix
    rw [Matrix.vandermonde_apply,← pow_mul,← pow_mul,Nat.mul_comm]
  ext a b
  change (Fᴴ*F) a b = _
  have hF (i : Fin (l+1)) :
      (Fᴴ) a i*F i b=((ζ^(a:ℕ))⁻¹*ζ^(b:ℕ))^(i:ℕ) := by
    rw [Matrix.conjTranspose_apply,hEntry,hEntry,star_pow,hInv,mul_pow]
  rw [Matrix.mul_apply]
  simp only [hF,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  split_ifs with h
  · subst b
    rw [inv_mul_cancel₀ (pow_ne_zero _ hζ₀)]
    simp
  · let w := (ζ^(a:ℕ))⁻¹*ζ^(b:ℕ)
    have hw : w≠1 := by
      intro he
      apply h
      apply Fin.ext
      apply hζ.pow_inj a.isLt b.isLt
      exact (inv_mul_eq_one₀ (pow_ne_zero _ hζ₀)).mp he
    have hPow (j : Fin (l+1)) : (ζ^(j:ℕ))^(l+1)=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    have hw₁ : w^(l+1)=1 := by
      unfold w
      rw [mul_pow,inv_pow,hPow,hPow,inv_one,mul_one]
    change (∑ i : Fin (l+1), w^(i:ℕ))=0
    rw [Fin.sum_univ_eq_sum_range,geom_sum_eq hw,hw₁,sub_self,zero_div]

def ginibreUnitaryCycleFourier (l : ℕ) : ComplexUnitary (Fin (l+1)) := by
  let F := ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))
  let s := (Real.sqrt ((l+1:ℕ):ℝ))⁻¹
  refine ⟨(s:ℂ) • F,?_⟩
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change ((s:ℂ) • F)ᴴ*((s:ℂ) • F)=1
  have hS : (s:ℂ)^2*((l+1:ℕ):ℂ)=1 := by
    norm_cast
    unfold s
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,
    conjTranspose_mul_ginibreCycleFourierMatrix (isPrimitiveRoot_ginibreCycleRoot (Nat.succ_ne_zero l)),
    smul_smul,hS,one_smul]

theorem ginibreUnitaryCycleFourier_first_col (l : ℕ) (i : Fin (l+1)) :
    (ginibreUnitaryCycleFourier l).val i 0=((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ) := by
  change (((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ):ℂ)*
    ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1)) i 0=_
  rw [ginibreCycleFourierMatrix_zero_col,mul_one]

theorem ginibreUnitaryCycleFourier_diagonalizes_average (l : ℕ) :
    (ginibreUnitaryCycleFourier l).valᴴ*ginibreCycleAveragingComplex (l+1)*
      (ginibreUnitaryCycleFourier l).val =
      Matrix.diagonal (fun j : Fin (l+1) ↦ (cycleAveragingFourierValue (l+1) j:ℂ)) := by
  let U := ginibreUnitaryCycleFourier l
  let P := ginibreCycleAveragingComplex (l+1)
  let F := ginibreCycleFourierMatrix (l+1) (ginibreCycleRoot (l+1))
  let D := Matrix.diagonal (fun j : Fin (l+1) ↦ (cycleAveragingFourierValue (l+1) j:ℂ))
  let s : ℂ := ((Real.sqrt ((l+1:ℕ):ℝ))⁻¹:ℝ)
  have h : P*U.val=U.val*D := by
    change P*(s • F)=(s • F)*D
    rw [Matrix.mul_smul,Matrix.smul_mul,ginibreCycleAveragingComplex_fourierValue l]
  have hu : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  change U.valᴴ*P*U.val=D
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,hu,Matrix.one_mul]

end NHBandPoisson
