module

public import NHBandPoisson.CrossoverGradedWordCoefficient

/-! The critical action coefficient of a particular word can be
computed using only its successive prefix and suffix splits. -/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "A" => CrossoverPositiveWordAlgebra
local notation "R" => CrossoverWordPolynomialReadout
local notation "P" => crossoverWordReadoutProduct

def crossoverUnitWordReadout (w : List (Fin 6)) : ℚ := if w=[] then 1 else 0

def crossoverReplicatedWordReadout (f : ℕ→ℚ) (l : Fin 6) (w : List (Fin 6)) : ℚ :=
  if w=List.replicate w.length l then f w.length else 0

private theorem wordReadout_single (j : ℕ) (l : Fin 6) (c : ℚ) :
    R (monomial j (MonoidAlgebra.single (FreeMonoid.ofList (List.replicate j l)) c))
      (crossoverReplicatedWordReadout (fun n ↦ if n=j then c else 0) l) := by
  intro n w
  have hWord (a b : List (Fin 6)) : FreeMonoid.ofList a=FreeMonoid.ofList b ↔ a=b :=
    ⟨fun h ↦ congrArg FreeMonoid.toList h,congrArg FreeMonoid.ofList⟩
  rw [Polynomial.coeff_monomial]
  by_cases hn : n=j
  · subst n
    simp only [ite_true,MonoidAlgebra.coeff_single]
    by_cases hw : j=w.length
    · subst j
      rw [ite_eq_left rfl,crossoverReplicatedWordReadout]
      by_cases H : w=List.replicate w.length l
      · rw [ite_eq_left H,ite_eq_left rfl,show FreeMonoid.ofList w=
          FreeMonoid.ofList (List.replicate w.length l) from congrArg FreeMonoid.ofList H,Finsupp.single_eq_same]
      · rw [ite_eq_right H,Finsupp.single_eq_of_ne (fun he ↦ H ((hWord _ _).mp he))]
    · have h : List.replicate j l≠w := by
        intro he
        apply hw
        simpa using congrArg List.length he
      simp [hw,h,Finsupp.single_apply,hWord,Ne.symm h]
  · by_cases h : n=w.length
    · subst n
      simp [Ne.symm hn,hn,crossoverReplicatedWordReadout]
    · simp [Ne.symm hn,h]

private theorem unitReadout_sound : R (1:Polynomial A) crossoverUnitWordReadout := by
  intro n w
  rw [Polynomial.coeff_one]
  by_cases hn : n=0
  · subst n
    cases w <;> simp [crossoverUnitWordReadout,MonoidAlgebra.one_def,Finsupp.single_apply]
  · by_cases hw : w=[]
    · subst w
      simp [hn,crossoverUnitWordReadout]
    · simp [hn,crossoverUnitWordReadout,hw]

private theorem readout_sum {ι : Type*} (s : Finset ι) (f : ι→Polynomial A) (g : ι→List (Fin 6)→ℚ)
    (h : ∀ i∈s,R (f i) (g i)) : R (∑ i∈s,f i) (fun w ↦ ∑ i∈s,g i w) := by
  intro j w
  simp only [Polynomial.finsetSum_coeff,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  by_cases hj : j=w.length
  · rw [ite_eq_left hj]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi,ite_eq_left hj]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [h i hi,ite_eq_right hj]

private theorem readout_sub {F G : Polynomial A} {f g : List (Fin 6)→ℚ}
    (hF : R F f) (hG : R G g) : R (F-G) (fun w ↦ f w-g w) := by
  intro n w
  rw [Polynomial.coeff_sub]
  change (F.coeff n).coeff (FreeMonoid.ofList w)-(G.coeff n).coeff (FreeMonoid.ofList w)=_
  rw [hF,hG]
  split_ifs <;> simp

private theorem readout_power {F : Polynomial A} {f : List (Fin 6)→ℚ} (hF : R F f) :
    ∀ n,R (F^n) (Nat.rec crossoverUnitWordReadout (fun _ g ↦ P g f) n)
  | 0 => by simpa using unitReadout_sound
  | n+1 => by rw [pow_succ]; exact crossoverWordPolynomialReadout_mul (readout_power hF n) hF

private theorem wordLetter_pow (l : Fin 6) (j : ℕ) :
    crossoverPositiveWordLetter l^j=MonoidAlgebra.single (FreeMonoid.ofList (List.replicate j l)) (1:ℚ) := by
  induction j with
  | zero => rw [pow_zero,MonoidAlgebra.one_def]; rfl
  | succ j ih =>
    rw [pow_succ',ih]
    change MonoidAlgebra.single (FreeMonoid.of l) (1:ℚ)*
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate j l)) 1=_
    rw [MonoidAlgebra.single_mul_single,one_mul]
    rfl

def crossoverExponentialWordReadout (l : Fin 6) (s : ℚ) :=
  crossoverReplicatedWordReadout (fun n ↦ if n<5 then (n.factorial:ℚ)⁻¹*s^n else 0) l

private theorem exponentialReadout_sound (l : Fin 6) (s : ℚ) :
    R (crossoverPositiveWordExp (s • crossoverPositiveWordLetter l)) (crossoverExponentialWordReadout l s) := by
  unfold crossoverPositiveWordExp
  have h (j : ℕ) :
      R (monomial j (((j.factorial:ℚ)⁻¹) • (s • crossoverPositiveWordLetter l)^j))
        (crossoverReplicatedWordReadout (fun n ↦ if n=j then (j.factorial:ℚ)⁻¹*s^j else 0) l) := by
    rw [smul_pow,smul_smul,wordLetter_pow,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    exact wordReadout_single j l _
  have hs := readout_sum (Finset.range 5) _ _ (fun j _ ↦ h j)
  intro j w
  rw [hs]
  congr 1
  unfold crossoverExponentialWordReadout crossoverReplicatedWordReadout
  by_cases hw : w=List.replicate w.length l
  · simp only [ite_eq_left hw,Finset.sum_ite_eq,Finset.mem_range]
  · simp only [ite_eq_right hw,Finset.sum_const_zero]

def crossoverNeumannWordReadout (l : Fin 6) :=
  crossoverReplicatedWordReadout (fun n ↦ if n<5 then 1 else 0) l

private theorem neumannReadout_sound (l : Fin 6) :
    R (crossoverPositiveWordNeumann (-crossoverPositiveWordLetter l)) (crossoverNeumannWordReadout l) := by
  unfold crossoverPositiveWordNeumann
  have h (j : ℕ) := wordReadout_single j l 1
  have h₁ : R (monomial 1 (MonoidAlgebra.single (FreeMonoid.ofList [l]) 1))
      (crossoverReplicatedWordReadout (fun n ↦ if n=1 then 1 else 0) l) := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h 4
  have he : crossoverPositiveWordLetter l=MonoidAlgebra.single (FreeMonoid.ofList [l]) 1 := rfl
  have hEven₂ : (-crossoverPositiveWordLetter l)^2=crossoverPositiveWordLetter l^2 := by simp
  have hEven₄ : (-crossoverPositiveWordLetter l)^4=crossoverPositiveWordLetter l^4 := by rw [neg_pow]; norm_num
  have hOdd : -monomial 3 ((-crossoverPositiveWordLetter l)^3)=
      monomial 3 (crossoverPositiveWordLetter l^3) := by rw [neg_pow]; norm_num
  have hLin : -monomial 1 (-crossoverPositiveWordLetter l)=monomial 1 (crossoverPositiveWordLetter l) := by
    rw [← Polynomial.monomial_neg,neg_neg]
  simp only [sub_eq_add_neg]
  rw [hLin,hOdd,hEven₂,hEven₄,wordLetter_pow,wordLetter_pow,wordLetter_pow,he]
  have hA := crossoverWordPolynomialReadout_add
    (crossoverWordPolynomialReadout_add (crossoverWordPolynomialReadout_add
      (crossoverWordPolynomialReadout_add unitReadout_sound h₁) h₂) h₃) h₄
  intro n w
  rw [hA]
  cases w with
  | nil => simp [crossoverUnitWordReadout,crossoverReplicatedWordReadout,crossoverNeumannWordReadout]
  | cons a w =>
    simp only [crossoverUnitWordReadout,List.cons_ne_nil,ite_false,crossoverNeumannWordReadout,crossoverReplicatedWordReadout]
    by_cases hz : (a::w)=List.replicate (a::w).length l
    · simp only [ite_eq_left hz]
      by_cases hLt : (a::w).length < 5
      · have hPos : 0 < (a::w).length := by simp
        interval_cases (a::w).length <;> norm_num
      · have hLen : 5≤(a::w).length := Nat.le_of_not_gt hLt
        have hLen' : 5≤w.length+1 := hLen
        have hw : w≠[] := by
          intro he
          subst w
          simp at hLen'
        simp [show ¬w.length+1<5 by omega,hw,show w.length≠1 by omega,
          show w.length≠2 by omega,show w.length≠3 by omega]
    · simp only [ite_eq_right hz,add_zero]

def crossoverAffineWordReadout (l : Fin 6) (w : List (Fin 6)) : ℚ :=
  crossoverUnitWordReadout w+crossoverReplicatedWordReadout (fun n ↦ if n=1 then -1 else 0) l w

private theorem affineReadout_sound (l : Fin 6) :
    R (1+monomial 1 (-crossoverPositiveWordLetter l)) (crossoverAffineWordReadout l) := by
  have h : -crossoverPositiveWordLetter l=MonoidAlgebra.single (FreeMonoid.ofList [l]) (-1:ℚ) := by
    exact (map_neg (MonoidAlgebra.singleAddHom (FreeMonoid.ofList [l])) (1:ℚ)).symm
  rw [h]
  exact crossoverWordPolynomialReadout_add unitReadout_sound (wordReadout_single 1 l (-1))

def crossoverPositiveGramDirectWordReadout (w : List (Fin 6)) : ℚ :=
  let D := crossoverExponentialWordReadout 0 (-1)
  let E := crossoverExponentialWordReadout 3 1
  let L := crossoverAffineWordReadout 1
  let R' := crossoverAffineWordReadout 2
  let B := crossoverNeumannWordReadout 4
  let C := crossoverNeumannWordReadout 5
  (1/3)*(P (P D L) (P R' D) w+crossoverUnitWordReadout w+P (P B E) (P E C) w)-crossoverUnitWordReadout w

private theorem gramReadout_sound : R crossoverPositiveCriticalGramWordPolynomial crossoverPositiveGramDirectWordReadout := by
  unfold crossoverPositiveCriticalGramWordPolynomial
  dsimp only
  have hD : R (crossoverPositiveWordExp (-crossoverPositiveWordLetter 0)) (crossoverExponentialWordReadout 0 (-1)) := by
    simpa using exponentialReadout_sound 0 (-1)
  have hE : R (crossoverPositiveWordExp (crossoverPositiveWordLetter 3)) (crossoverExponentialWordReadout 3 1) := by
    simpa using exponentialReadout_sound 3 1
  have hI := crossoverWordPolynomialReadout_mul
    (crossoverWordPolynomialReadout_mul hD (affineReadout_sound 1))
    (crossoverWordPolynomialReadout_mul (affineReadout_sound 2) hD)
  have hJ := crossoverWordPolynomialReadout_mul
    (crossoverWordPolynomialReadout_mul (neumannReadout_sound 4) hE)
    (crossoverWordPolynomialReadout_mul hE (neumannReadout_sound 5))
  exact readout_sub (crossoverWordPolynomialReadout_smul _
    (crossoverWordPolynomialReadout_add (crossoverWordPolynomialReadout_add hI unitReadout_sound) hJ))
    unitReadout_sound

def crossoverPositiveDirectWordCoefficient (w : List (Fin 6)) : ℚ :=
  let power (n : ℕ) : List (Fin 6)→ℚ := Nat.rec crossoverUnitWordReadout (fun _ g ↦ P g crossoverPositiveGramDirectWordReadout) n
  crossoverPositiveGramDirectWordReadout w+(-1/2)*power 2 w+(1/3)*power 3 w+(-1/4)*power 4 w

theorem crossoverPositiveDirectWordCoefficient_sound :
    R crossoverPositiveCriticalActionWordPolynomial crossoverPositiveDirectWordCoefficient := by
  unfold crossoverPositiveCriticalActionWordPolynomial
  exact crossoverWordPolynomialReadout_add
    (crossoverWordPolynomialReadout_add
      (crossoverWordPolynomialReadout_add gramReadout_sound
        (crossoverWordPolynomialReadout_smul (-1/2) (readout_power gramReadout_sound 2)))
      (crossoverWordPolynomialReadout_smul (1/3) (readout_power gramReadout_sound 3)))
    (crossoverWordPolynomialReadout_smul (-1/4) (readout_power gramReadout_sound 4))

theorem coeff_crossoverPositiveCriticalActionWordPolynomial_eq_direct (j : ℕ) (w : Fin j→Fin 6) :
    (crossoverPositiveCriticalActionWordPolynomial.coeff j).coeff
      (FreeMonoid.ofList (List.ofFn w))=crossoverPositiveDirectWordCoefficient (List.ofFn w) := by
  rw [crossoverPositiveDirectWordCoefficient_sound j]
  simp

end NHBandPoisson
