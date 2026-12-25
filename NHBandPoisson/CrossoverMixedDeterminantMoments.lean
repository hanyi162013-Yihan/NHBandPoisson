module

public import NHBandPoisson.DeterminantMoment

/-! The product of two determinants of independent-row matrices uses
their mixed row moments. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem det_mul_conj_eq_determinantMoment (A B : Matrix I I ℂ) :
    A.det*conj B.det=determinantMoment (fun i ↦ Matrix.of fun j k ↦ A i j*conj (B i k)) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hA (M : Matrix I I ℂ) : M.det=∑ σ : Equiv.Perm I,ε σ*∏ i,M i (σ i) := by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    rfl
  rw [hA A,hA B,map_sum,Finset.sum_mul]
  unfold determinantMoment
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul,map_prod]
  simp only [Matrix.of_apply,Finset.prod_mul_distrib]
  dsimp only [ε]
  ring

theorem integral_det_mul_conj_eq_determinantMoment {Ω : I→Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (a b : ∀ i, Ω i→I→ℂ)
    (h : ∀ i j k, Integrable (fun x ↦ a i x j*conj (b i x k)) (μ i)) :
    (∫ x : ∀ i, Ω i, (Matrix.of (fun i j ↦ a i (x i) j)).det*
      conj ((Matrix.of (fun i j ↦ b i (x i) j)).det) ∂Measure.pi μ) =
      determinantMoment (fun i ↦ Matrix.of fun j k ↦ ∫ x,a i x j*conj (b i x k) ∂μ i) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let Q (σ τ : Equiv.Perm I) (x : ∀ i,Ω i) := ε σ*conj (ε τ)*
    ∏ i,a i (x i) (σ i)*conj (b i (x i) (τ i))
  have hQ (σ τ : Equiv.Perm I) : Integrable (Q σ τ) (Measure.pi μ) :=
    (Integrable.fintype_prod_dep (fun i ↦ h i (σ i) (τ i))).const_mul _
  simp_rw [det_mul_conj_eq_determinantMoment, determinantMoment, Matrix.of_apply]
  change (∫ x,∑ σ : Equiv.Perm I,∑ τ : Equiv.Perm I,Q σ τ x ∂Measure.pi μ)=_
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun τ _ ↦ hQ σ τ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ (fun τ _ ↦ hQ σ τ)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  unfold Q
  rw [integral_const_mul,integral_fintype_prod_eq_prod (fun i x ↦ a i x (σ i)*conj (b i x (τ i)))]

theorem integrable_det_mul_conj_of_rows {Ω : I→Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, SigmaFinite (μ i)]
    (a b : ∀ i, Ω i→I→ℂ)
    (h : ∀ i j k, Integrable (fun x ↦ a i x j*conj (b i x k)) (μ i)) :
    Integrable (fun x : ∀ i,Ω i ↦ (Matrix.of (fun i j ↦ a i (x i) j)).det *
      conj ((Matrix.of (fun i j ↦ b i (x i) j)).det)) (Measure.pi μ) := by
  simp_rw [det_mul_conj_eq_determinantMoment,determinantMoment,Matrix.of_apply]
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro τ _
  exact (Integrable.fintype_prod_dep (fun i ↦ h i (σ i) (τ i))).const_mul _

end NHBandPoisson
