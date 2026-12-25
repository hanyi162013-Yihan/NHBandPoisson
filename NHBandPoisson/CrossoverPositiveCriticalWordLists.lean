module

public import NHBandPoisson.CrossoverPositiveWordList

/-! Computing a coefficient by truncated convolution avoids expanding
the unused degrees of the positive chart polynomial. The list
interpretation is proved equal to the original coefficient. -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "L" => CrossoverPositiveWordList
local notation "A" => CrossoverPositiveWordAlgebra
local notation "V" => crossoverPositiveWordListValue
local notation "P" => crossoverPositiveWordListProduct
local notation "S" => crossoverPositiveWordListScale

def crossoverPositiveUnitWordList (j : ℕ) : L :=
  if j=0 then [(1,[])] else []

def crossoverPositiveExponentialWordList (l : Fin 6) (s : ℚ) (j : ℕ) : L :=
  if j < 5 then [(s^j/(j.factorial:ℚ),List.replicate j l)] else []

def crossoverPositiveNeumannWordList (l : Fin 6) (j : ℕ) : L :=
  if j < 5 then [(1,List.replicate j l)] else []

def crossoverPositiveAffineWordList (l : Fin 6) (j : ℕ) : L :=
  if j=1 then [(-1,[l])] else crossoverPositiveUnitWordList j

def crossoverPositiveCriticalGramWordList (j : ℕ) : L :=
  let D := crossoverPositiveExponentialWordList 0 (-1)
  let E := crossoverPositiveExponentialWordList 3 1
  let U := crossoverPositiveAffineWordList 1
  let R := crossoverPositiveAffineWordList 2
  let B := crossoverPositiveNeumannWordList 4
  let C := crossoverPositiveNeumannWordList 5
  if j=0 then [] else S (1/3) (P (P D U) (P R D) j++P (P B E) (P E C) j)

def crossoverPositiveCriticalActionWordList (j : ℕ) : L :=
  let G := crossoverPositiveCriticalGramWordList
  let G₂ := P G G
  let G₃ := P G₂ G
  let G₄ := P G₃ G
  G j++S (-1/2) (G₂ j)++S (1/3) (G₃ j)++S (-1/4) (G₄ j)

private theorem crossoverPositiveWordLetter_pow (l : Fin 6) (j : ℕ) :
    crossoverPositiveWordLetter l^j=MonoidAlgebra.single (FreeMonoid.ofList (List.replicate j l)) (1:ℚ) := by
  induction j with
  | zero => rw [pow_zero,MonoidAlgebra.one_def]; rfl
  | succ j ih =>
    rw [pow_succ',ih]
    change MonoidAlgebra.single (FreeMonoid.of l) (1:ℚ)*
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate j l)) 1=_
    rw [MonoidAlgebra.single_mul_single,one_mul]
    rfl

private theorem val_single_word (l : Fin 6) (u : ℚ) (j : ℕ) :
    V [(u,List.replicate j l)]=u • crossoverPositiveWordLetter l^j := by
  rw [crossoverPositiveWordLetter_pow,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  simp [crossoverPositiveWordListValue]

private theorem val_unit (j : ℕ) : V (crossoverPositiveUnitWordList j)=(1:Polynomial A).coeff j := by
  cases j <;> simp [crossoverPositiveUnitWordList,crossoverPositiveWordListValue,Polynomial.coeff_one,
    MonoidAlgebra.one_def]

private theorem val_exp (l : Fin 6) (s : ℚ) (j : ℕ) :
    V (crossoverPositiveExponentialWordList l s j)=
      (crossoverPositiveWordExp (s • crossoverPositiveWordLetter l)).coeff j := by
  unfold crossoverPositiveWordExp crossoverPositiveExponentialWordList
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  split_ifs with hj
  · rw [val_single_word,smul_pow,smul_smul]
    congr 1
    ring
  · rfl

private theorem val_neumann (l : Fin 6) (j : ℕ) :
    V (crossoverPositiveNeumannWordList l j)=(crossoverPositiveWordNeumann (-crossoverPositiveWordLetter l)).coeff j := by
  by_cases hj : j < 5
  · rw [crossoverPositiveNeumannWordList,ite_eq_left hj,val_single_word,one_smul]
    interval_cases j <;> norm_num [crossoverPositiveWordNeumann,Polynomial.coeff_add,
      Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_monomial,neg_pow,MonoidAlgebra.one_def]
  · rw [crossoverPositiveNeumannWordList,ite_eq_right hj]
    have h₀ : j≠0 := by omega
    have h₁ : 1≠j := by omega
    have h₂ : 2≠j := by omega
    have h₃ : 3≠j := by omega
    have h₄ : 4≠j := by omega
    simp [crossoverPositiveWordListValue,crossoverPositiveWordNeumann,Polynomial.coeff_add,
      Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_monomial,h₀,h₁,h₂,h₃,h₄]

private theorem val_affine (l : Fin 6) (j : ℕ) :
    V (crossoverPositiveAffineWordList l j)=(1+monomial 1 (-crossoverPositiveWordLetter l)).coeff j := by
  unfold crossoverPositiveAffineWordList
  by_cases hj : j=1
  · subst j
    change V [(-1,List.replicate 1 l)]=_
    rw [val_single_word]
    simp [Polynomial.coeff_one]
  · simp [hj,Ne.symm hj,val_unit,Polynomial.coeff_add,Polynomial.coeff_monomial]

private theorem val_product {f g : ℕ→L} {D E : Polynomial A}
    (hD : ∀ j,V (f j)=D.coeff j) (hE : ∀ j,V (g j)=E.coeff j) (j : ℕ) :
    V (P f g j)=(D*E).coeff j := by
  rw [crossoverPositiveWordListValue_product,Polynomial.coeff_mul]
  simp_rw [hD,hE]

theorem crossoverPositiveCriticalGramWordList_value (j : ℕ) :
    V (crossoverPositiveCriticalGramWordList j)=crossoverPositiveCriticalGramWordPolynomial.coeff j := by
  unfold crossoverPositiveCriticalGramWordList crossoverPositiveCriticalGramWordPolynomial
  dsimp only
  have hD : ∀ j,V (crossoverPositiveExponentialWordList 0 (-1) j)=
      (crossoverPositiveWordExp (-crossoverPositiveWordLetter 0)).coeff j := fun j ↦ by simpa using val_exp 0 (-1) j
  have hE : ∀ j,V (crossoverPositiveExponentialWordList 3 1 j)=
      (crossoverPositiveWordExp (crossoverPositiveWordLetter 3)).coeff j := fun j ↦ by simpa using val_exp 3 1 j
  have hI := val_product (val_product hD (val_affine 1)) (val_product (val_affine 2) hD)
  have hH := val_product (val_product (val_neumann 4) hE) (val_product hE (val_neumann 5))
  rw [Polynomial.coeff_sub,Polynomial.coeff_smul,Polynomial.coeff_add,Polynomial.coeff_add]
  by_cases hj : j=0
  · subst j
    rw [ite_eq_left rfl,← hI 0,← hH 0,← val_unit 0]
    norm_num [crossoverPositiveWordListProduct,List.range_succ,crossoverPositiveExponentialWordList,
      crossoverPositiveAffineWordList,crossoverPositiveNeumannWordList,crossoverPositiveUnitWordList,
      crossoverPositiveWordListMul,crossoverPositiveWordListValue,FreeMonoid.ofList_nil,
      ← MonoidAlgebra.one_def,← add_smul]
    have hThree : (3:A)=algebraMap ℚ A (3:ℚ) := (map_natCast (algebraMap ℚ A) 3).symm
    rw [Algebra.smul_def,hThree,← map_mul,show ((1:ℚ)/3)*3=1 by norm_num,map_one,sub_self]
  · rw [ite_eq_right hj,crossoverPositiveWordListValue_scale,crossoverPositiveWordListValue_append,hI,hH]
    simp [Polynomial.coeff_one,hj]

theorem crossoverPositiveCriticalActionWordList_value (j : ℕ) :
    V (crossoverPositiveCriticalActionWordList j)=crossoverPositiveCriticalActionWordPolynomial.coeff j := by
  unfold crossoverPositiveCriticalActionWordList crossoverPositiveCriticalActionWordPolynomial
  dsimp only
  let hG := crossoverPositiveCriticalGramWordList_value
  have h₂ := val_product hG hG
  have h₃ := val_product h₂ hG
  have h₄ := val_product h₃ hG
  simp only [crossoverPositiveWordListValue_append,crossoverPositiveWordListValue_scale,
    crossoverPositiveCriticalGramWordList_value,h₂,h₃,h₄,Polynomial.coeff_add,Polynomial.coeff_smul,
    pow_succ,pow_zero,one_mul,add_assoc]

end NHBandPoisson
