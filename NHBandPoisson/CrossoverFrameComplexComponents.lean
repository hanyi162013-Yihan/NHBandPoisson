module

public import NHBandPoisson.CrossoverFramePhaseConjugation
public import NHBandPoisson.CrossoverFourPhaseAveraging
public import NHBandPoisson.GinibreFrameTangentEnergy

/-! The real orthonormal coordinates expand into diagonal, shear,
and conjugate shear coordinates with oriented phase charges. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k

def crossoverFrameComplexComponent (x : X) : K → ℂ
  | .inl i => x.1 i
  | .inr (.inl p) => x.2 p
  | .inr (.inr p) => conj (x.2 p)

def crossoverFrameComplexComponentChoice (p : K) (b : Fin 2) : K :=
  match p with
  | .inl i => .inl i
  | .inr (.inl i) | .inr (.inr i) => if b = 0 then .inr (.inl i) else .inr (.inr i)

def crossoverFrameComplexComponentWeight (p : K) (b : Fin 2) : ℂ :=
  match p with
  | .inl _ => if b = 0 then 1 else 0
  | .inr (.inl _) => (Real.sqrt 2 : ℂ) / 2
  | .inr (.inr _) => if b = 0 then -Complex.I * (Real.sqrt 2 : ℂ) / 2
      else Complex.I * (Real.sqrt 2 : ℂ) / 2

theorem ofReal_ginibreHermitianTangentComponent_eq_complex_sum (x : X) (p : K) :
    (ginibreHermitianTangentComponent x p : ℂ) =
      ∑ b : Fin 2, crossoverFrameComplexComponentWeight p b *
        crossoverFrameComplexComponent x (crossoverFrameComplexComponentChoice p b) := by
  rcases p with i | (p | p)
  · simp [ginibreHermitianTangentComponent, crossoverFrameComplexComponentWeight,
      crossoverFrameComplexComponentChoice, crossoverFrameComplexComponent]
  · rw [Fin.sum_univ_two]
    apply Complex.ext <;>
      simp [ginibreHermitianTangentComponent, crossoverFrameComplexComponentWeight,
        crossoverFrameComplexComponentChoice, crossoverFrameComplexComponent,
        Complex.mul_re, Complex.mul_im]
    ring
  · rw [Fin.sum_univ_two]
    apply Complex.ext <;>
      simp [ginibreHermitianTangentComponent, crossoverFrameComplexComponentWeight,
        crossoverFrameComplexComponentChoice, crossoverFrameComplexComponent,
        Complex.mul_re, Complex.mul_im] <;> ring

def crossoverFrameComplexComponentEndpoints : K → Option (Fin k × Fin k)
  | .inl _ => none
  | .inr (.inl p) => some (p.1, p.2.val)
  | .inr (.inr p) => some (p.2.val, p.1)

def crossoverFrameComplexComponentPhase (u : Fin k → ℂ) (p : K) : ℂ :=
  match crossoverFrameComplexComponentEndpoints p with
  | none => 1
  | some (i, j) => u i * conj (u j)

theorem crossoverFrameComplexComponent_phaseTwist (u : Fin k → ℂ) (x : X) (p : K) :
    crossoverFrameComplexComponent (crossoverFramePhaseTwist u x) p =
      crossoverFrameComplexComponentPhase u p * crossoverFrameComplexComponent x p := by
  rcases p with i | (p | p)
  · simp [crossoverFrameComplexComponent, crossoverFramePhaseTwist, crossoverFrameComplexComponentPhase,
      crossoverFrameComplexComponentEndpoints]
  · simp only [crossoverFrameComplexComponent, crossoverFramePhaseTwist, crossoverFrameComplexComponentPhase,
      crossoverFrameComplexComponentEndpoints]
    ring
  · simp only [crossoverFrameComplexComponent, crossoverFramePhaseTwist, crossoverFrameComplexComponentPhase,
      crossoverFrameComplexComponentEndpoints, map_mul, Complex.conj_conj]
    ring

def crossoverFrameComplexPositiveCharge (p : K) (i : Fin k) : ℕ :=
  if (crossoverFrameComplexComponentEndpoints p).map Prod.fst = some i then 1 else 0

def crossoverFrameComplexNegativeCharge (p : K) (i : Fin k) : ℕ :=
  if (crossoverFrameComplexComponentEndpoints p).map Prod.snd = some i then 1 else 0

theorem crossoverFrameComplexPositiveCharge_le_one (p : K) (i : Fin k) :
    crossoverFrameComplexPositiveCharge p i ≤ 1 := by
  unfold crossoverFrameComplexPositiveCharge
  split_ifs <;> decide

theorem crossoverFrameComplexNegativeCharge_le_one (p : K) (i : Fin k) :
    crossoverFrameComplexNegativeCharge p i ≤ 1 := by
  unfold crossoverFrameComplexNegativeCharge
  split_ifs <;> decide

theorem crossoverFrameComplexComponentPhase_I_pow (a : Fin k → Fin 4) (p : K) :
    crossoverFrameComplexComponentPhase (fun i ↦ Complex.I ^ (a i).val) p =
      ∏ i, Complex.I ^ ((crossoverFrameComplexPositiveCharge p i +
        3 * crossoverFrameComplexNegativeCharge p i) * (a i).val) := by
  let J := Fin k
  have h (i j : J) :
      (∏ t : J, Complex.I ^ (((if i = t then 1 else 0) + 3 * (if j = t then 1 else 0)) * (a t).val)) =
        Complex.I ^ (a i).val * Complex.I ^ (3 * (a j).val) := by
    simp_rw [Nat.add_mul, pow_add, Finset.prod_mul_distrib]
    have h₁ (t : J) : Complex.I ^ ((if i = t then 1 else 0) * (a t).val) =
        if i = t then Complex.I ^ (a t).val else 1 := by split_ifs <;> simp
    have h₂ (t : J) : Complex.I ^ ((3 * (if j = t then 1 else 0)) * (a t).val) =
        if j = t then Complex.I ^ (3 * (a t).val) else 1 := by split_ifs <;> simp
    simp_rw [h₁, h₂, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
  unfold crossoverFrameComplexComponentPhase crossoverFrameComplexPositiveCharge crossoverFrameComplexNegativeCharge
  cases he : crossoverFrameComplexComponentEndpoints p with
  | none => simp
  | some e =>
    rcases e with ⟨i, j⟩
    simp only [Option.map_some, Option.some.injEq, complex_conj_I_pow]
    exact (h i j).symm

end NHBandPoisson
