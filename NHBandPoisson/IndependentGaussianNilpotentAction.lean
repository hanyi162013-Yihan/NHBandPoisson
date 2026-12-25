module

public import NHBandPoisson.IndependentGaussianExponentialAveraging

/-! The sum of the Gaussian contractions is the complete averaged interaction. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {A : Type*} [Ring A] [Algebra ℂ A] [Module ℚ A] [IsScalarTower ℚ ℂ A]

omit [Algebra ℂ A] [IsScalarTower ℚ ℂ A] in
private theorem nilpotentExp_sum_eq_orderedAlgebraProduct {n : ℕ}
    (a : Fin n → A) (hn : ∀ i, IsNilpotent (a i)) (hc : ∀ i j, Commute (a i) (a j)) :
    IsNilpotent.exp (∑ i, a i) = orderedAlgebraProduct (fun i ↦ IsNilpotent.exp (a i)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    rw [IsNilpotent.exp_eq_sum (k := 1) (show (0:A)^1 = 0 by simp)]
    simp [orderedAlgebraProduct]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hC : Commute (a 0) (∑ j : Fin n, a j.succ) :=
      Commute.sum_right _ _ _ (fun j _ ↦ hc 0 j.succ)
    have hN : IsNilpotent (∑ j : Fin n, a j.succ) :=
      Commute.isNilpotent_sum (fun j _ ↦ hn j.succ) (fun i j _ _ ↦ hc i.succ j.succ)
    rw [IsNilpotent.exp_add_of_commute hC (hn 0) hN,orderedAlgebraProduct_succ,
      ih (fun j ↦ a j.succ) (fun j ↦ hn j.succ) (fun i j ↦ hc i.succ j.succ)]
    rfl

omit [Algebra ℂ A] [IsScalarTower ℚ ℂ A] in
private theorem nilpotentExp_add_sum_eq_mul_ordered {n : ℕ}
    (p : A) (hp : IsNilpotent p) (a : Fin n → A) (hn : ∀ i, IsNilpotent (a i))
    (hc : ∀ i j, Commute (a i) (a j)) (hpC : ∀ i, Commute p (a i)) :
    IsNilpotent.exp (p + ∑ i, a i) =
      IsNilpotent.exp p * orderedAlgebraProduct (fun i ↦ IsNilpotent.exp (a i)) := by
  rw [IsNilpotent.exp_add_of_commute (Commute.sum_right _ _ _ (fun i _ ↦ hpC i)) hp
    (Commute.isNilpotent_sum (fun i _ ↦ hn i) (fun i j _ _ ↦ hc i j)),
    nilpotentExp_sum_eq_orderedAlgebraProduct a hn hc]

/-- The averaged nilpotent exponential depends on the Gaussian channels
only through the sum of their contractions. -/
theorem integral_independentCircularGaussian_nilpotentExp {n : ℕ} (r : ℕ)
    (σ : Fin n → ℝ≥0) (p : A) (hp : IsNilpotent p) (b c : Fin n → A)
    (hb : ∀ i, (b i)^(r+1) = 0) (hc : ∀ i, (c i)^(r+1) = 0)
    (hbb : ∀ i j, Commute (b i) (b j)) (hbc : ∀ i j, Commute (b i) (c j))
    (hcc : ∀ i j, Commute (c i) (c j)) (hpb : ∀ i, Commute p (b i)) (hpc : ∀ i, Commute p (c i))
    (ℓ : A →ₗ[ℂ] ℂ) :
    (∫ z : Fin n → ℂ, ℓ (IsNilpotent.exp (p + ∑ i, (z i • b i + conj (z i) • c i)))
        ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
      ℓ (IsNilpotent.exp (p + ∑ i, ((2*(σ i:ℝ):ℂ)) • (b i*c i))) := by
  let E (z : Fin n → ℂ) (i : Fin n) := z i • b i + conj (z i) • c i
  let D (i : Fin n) := (2*(σ i:ℝ):ℂ) • (b i*c i)
  let ℓ₀ := ℓ.comp (LinearMap.mulLeft ℂ (IsNilpotent.exp p))
  have hE (z : Fin n → ℂ) (i : Fin n) : IsNilpotent (E z i) :=
    (((hbc i i).smul_left (z i)).smul_right (conj (z i))).isNilpotent_add
      ((show IsNilpotent (b i) from ⟨r+1,hb i⟩).smul _) ((show IsNilpotent (c i) from ⟨r+1,hc i⟩).smul _)
  have hEC (z : Fin n → ℂ) (i j : Fin n) : Commute (E z i) (E z j) := by
    apply Commute.add_left
    · exact (((hbb i j).smul_left _).smul_right _).add_right (((hbc i j).smul_left _).smul_right _)
    · exact ((((hbc j i).symm).smul_left _).smul_right _).add_right (((hcc i j).smul_left _).smul_right _)
  have hEP (z : Fin n → ℂ) (i : Fin n) : Commute p (E z i) :=
    ((hpb i).smul_right _).add_right ((hpc i).smul_right _)
  have hD (i : Fin n) : (D i)^(r+1) = 0 := by
    unfold D
    rw [smul_pow,(hbc i i).mul_pow,hb i,zero_mul,smul_zero]
  have hDC (i j : Fin n) : Commute (D i) (D j) :=
    (((((hbb i j).mul_right (hbc i j)).mul_left (((hbc j i).symm).mul_right (hcc i j))).smul_left _).smul_right _)
  have hDP (i : Fin n) : Commute p (D i) := ((hpb i).mul_right (hpc i)).smul_right _
  have hLeft (z : Fin n → ℂ) :
      IsNilpotent.exp (p + ∑ i, E z i) =
        IsNilpotent.exp p * orderedAlgebraProduct (fun i ↦ gaussianFiniteExponentialProduct r (b i) (c i) (z i)) := by
    rw [nilpotentExp_add_sum_eq_mul_ordered p hp (E z) (hE z) (hEC z) (hEP z)]
    simp_rw [gaussianFiniteExponentialProduct_eq_nilpotentExp r _ _ (hbc _ _) (hb _) (hc _)]
    rfl
  have hRight : IsNilpotent.exp (p + ∑ i, D i) =
      IsNilpotent.exp p * orderedAlgebraProduct (fun i ↦ finiteAlgebraExponential r (D i)) := by
    rw [nilpotentExp_add_sum_eq_mul_ordered p hp D (fun i ↦ ⟨r+1,hD i⟩) hDC hDP]
    simp_rw [finiteAlgebraExponential_eq_nilpotentExp r _ (hD _)]
  change (∫ z, ℓ (IsNilpotent.exp (p + ∑ i, E z i)) ∂Measure.pi (fun i ↦ circularGaussian (σ i))) =
    ℓ (IsNilpotent.exp (p + ∑ i, D i))
  simp_rw [hLeft,hRight]
  exact integral_orderedAlgebraProduct_gaussianFiniteExponential r σ b c (fun i ↦ hbc i i) ℓ₀

end NHBandPoisson
