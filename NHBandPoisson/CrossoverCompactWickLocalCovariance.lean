module

public import NHBandPoisson.CrossoverCompactCubicCrossingWords
public import NHBandPoisson.CrossoverWickColoredCovariance

/-! The exact local covariance of the two signed compact Wick
words is the cubic trace tensor norm times the scalar crossing. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin k

def crossoverCompactWickLocalScore (k : ℕ) {J : Type*} [Fintype J] [DecidableEq J]
    (A : Fin 2→J→ℝ) (x : J×I[k]→ℝ) : ℝ :=
  (crossoverColoredWickTriple crossoverCompactCubicTraceTensor (A ∘ crossoverCompactCubicCurrentWord) x-
    crossoverColoredWickTriple crossoverCompactCubicTraceTensor (A ∘ crossoverCompactCubicPreviousWord) x)/54

set_option maxHeartbeats 7000000 in
theorem integrable_and_integral_crossoverCompactWickLocalScore_mul (k : ℕ)
    {J : Type*} [Fintype J] [DecidableEq J] (A B : Fin 2→J→ℝ) :
    let μ := Measure.pi (fun _ : J×I[k] ↦ gaussianReal 0 1)
    let C (i j : Fin 2) := ∑ t,A i t*B j t
    Integrable (fun x ↦ crossoverCompactWickLocalScore k A x*crossoverCompactWickLocalScore k B x) μ ∧
    (∫ x,crossoverCompactWickLocalScore k A x*crossoverCompactWickLocalScore k B x ∂μ)=
      (((k:ℝ)^3+k)/2)/(54:ℝ)^2*crossoverCompactCubicCrossing (C 0 0) (C 0 1) (C 1 0) (C 1 1) := by
  intro μ C
  let a := crossoverCompactCubicPreviousWord
  let b := crossoverCompactCubicCurrentWord
  let T := @crossoverCompactCubicTraceTensor k
  let F (p q : Fin 3→Fin 2) (x : J×I[k]→ℝ) :=
    crossoverColoredWickTriple T (A ∘ p) x*crossoverColoredWickTriple T (B ∘ q) x
  let D := ((k:ℝ)^3+k)/2
  have hM (p q : Fin 3→Fin 2) : Integrable (F p q) μ ∧ (∫ x,F p q x ∂μ)=
      D*crossoverCompactCubicWordPairing C p q := by
    have h := integrable_and_integral_crossoverColoredWickTriple_mul T
      crossoverCompactCubicTraceTensor_comp_perm (A ∘ p) (B ∘ q)
    simpa only [T,F,D,C,μ,crossoverCompactCubicWordPairing,Function.comp_apply,
      sum_sq_crossoverCompactCubicTraceTensor] using h
  let G (x : J×I[k]→ℝ) := F a a x-F a b x-F b a x+F b b x
  have hExp (x : J×I[k]→ℝ) :
      crossoverCompactWickLocalScore k A x*crossoverCompactWickLocalScore k B x=
        (1/(54:ℝ)^2)*G x := by
    dsimp only [crossoverCompactWickLocalScore,G,F,a,b,T]
    ring
  have hI : Integrable G μ := (((hM a a).1.sub (hM a b).1).sub (hM b a).1).add (hM b b).1
  refine ⟨(hI.const_mul _).congr (ae_of_all _ fun x ↦ (hExp x).symm),?_⟩
  simp_rw [hExp]
  rw [integral_const_mul]
  have hG : (∫ x,G x ∂μ)=
      D*(crossoverCompactCubicWordPairing C a a-crossoverCompactCubicWordPairing C a b-
        crossoverCompactCubicWordPairing C b a+crossoverCompactCubicWordPairing C b b) := by
    unfold G
    erw [integral_add (((hM a a).1.sub (hM a b).1).sub (hM b a).1) (hM b b).1,
      integral_sub ((hM a a).1.sub (hM a b).1) (hM b a).1,integral_sub (hM a a).1 (hM a b).1,
      (hM a a).2,(hM a b).2,(hM b a).2,(hM b b).2]
    ring
  rw [hG,show crossoverCompactCubicWordPairing C a a-crossoverCompactCubicWordPairing C a b-
    crossoverCompactCubicWordPairing C b a+crossoverCompactCubicWordPairing C b b=_ from
      crossoverCompactCubicCrossing_eq_wordPairings C]
  dsimp only [D]
  ring

end NHBandPoisson
