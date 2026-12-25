module

public import PeriodicBands.OriginalProfileResolvent
public import EllipticLaw.Appendix.HermitizedResolventRows

/-! # Exact expected row equations for the original independent array -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_profile_noise_entry_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x => ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ)) (originalFlatEntryMeasure laws) := by
  have hi := (measurePreserving_eval (fun p => (laws p).law) (i, j)).integrable_comp_of_integrable
    (laws (i, j)).integrable
  exact (hi.const_mul (Real.sqrt (S i j))).ofReal

theorem original_noise_resolvent_product_integrable (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : ι) (a b : ι ⊕ ι) :
    Integrable (fun x => ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * originalProfileResolvent S D ξ x a b)
      (originalFlatEntryMeasure laws) :=
  (original_profile_noise_entry_integrable laws S i j).mul_bdd
    (originalProfileResolvent_entry_integrable laws S D hξ a b).aestronglyMeasurable
    (ae_of_all _ (fun x => originalProfileResolvent_entry_norm_le S D hξ x a b))

theorem originalProfileResolvent_upper_row (S : Matrix ι ι ℝ) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (x : ι × ι → ℝ) (i : ι) (q : ι ⊕ ι) :
    let R := originalProfileResolvent S (Matrix.scalar ι z) ξ x
    z * R (Sum.inr i) q - ξ * R (Sum.inl i) q +
      (∑ j, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * R (Sum.inr j) q) =
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q := by
  intro R
  have h := hermitization_resolvent_upper_row (varianceProfileMatrix S (Matrix.scalar ι z) x) hξ.ne' i q
  simp only [varianceProfileMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  change _ + _ - _ = _ at h
  simpa only [R, originalProfileResolvent, Matrix.scalar_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! h

theorem originalProfileResolvent_lower_row (S : Matrix ι ι ℝ) (z : ℂ)
    {ξ : ℂ} (hξ : 0 < ξ.im) (x : ι × ι → ℝ) (i : ι) (q : ι ⊕ ι) :
    let R := originalProfileResolvent S (Matrix.scalar ι z) ξ x
    conj z * R (Sum.inl i) q - ξ * R (Sum.inr i) q +
      (∑ j, ((Real.sqrt (S j i) * x (j, i) : ℝ) : ℂ) * R (Sum.inl j) q) =
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q := by
  intro R
  have h := hermitization_resolvent_lower_row (varianceProfileMatrix S (Matrix.scalar ι z) x) hξ.ne' i q
  simp only [varianceProfileMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, map_add,
    Complex.conj_ofReal, apply_ite (conj), map_zero, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa only [R, originalProfileResolvent, Matrix.scalar_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using! h

theorem expectedOriginalProfileResolvent_upper_row (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) (q : ι ⊕ ι) :
    let G := expectedOriginalProfileResolvent laws S (Matrix.scalar ι z) ξ
    z * G (Sum.inr i) q - ξ * G (Sum.inl i) q +
      (∑ j, ∫ x, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) *
        originalProfileResolvent S (Matrix.scalar ι z) ξ x (Sum.inr j) q ∂originalFlatEntryMeasure laws) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q := by
  intro G
  let R := originalProfileResolvent S (Matrix.scalar ι z) ξ
  let μ := originalFlatEntryMeasure laws
  have h1 := (originalProfileResolvent_entry_integrable laws S (Matrix.scalar ι z) hξ (Sum.inr i) q).const_mul z
  have h2 := (originalProfileResolvent_entry_integrable laws S (Matrix.scalar ι z) hξ (Sum.inl i) q).const_mul ξ
  have h3 : Integrable (fun x => ∑ j, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * R x (Sum.inr j) q) μ :=
    integrable_finsetSum _ (fun j _ => original_noise_resolvent_product_integrable laws S (Matrix.scalar ι z) hξ i j (Sum.inr j) q)
  have h := integral_congr_ae (ae_of_all μ (fun x => originalProfileResolvent_upper_row S z hξ x i q))
  change (∫ x, z * R x (Sum.inr i) q - ξ * R x (Sum.inl i) q +
    (∑ j, ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) * R x (Sum.inr j) q) ∂μ) =
      ∫ _ : ι × ι → ℝ, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inl i) q ∂μ at h
  have h12 : Integrable (fun x => z * R x (Sum.inr i) q - ξ * R x (Sum.inl i) q) μ := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun j _ => original_noise_resolvent_product_integrable laws S (Matrix.scalar ι z) hξ i j (Sum.inr j) q),
    integral_const, probReal_univ, one_smul] at h
  simpa only [G, R, expectedOriginalProfileResolvent_apply laws S (Matrix.scalar ι z) hξ] using! h

theorem expectedOriginalProfileResolvent_lower_row (laws : ι × ι → RealEntryLaw)
    (S : Matrix ι ι ℝ) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (i : ι) (q : ι ⊕ ι) :
    let G := expectedOriginalProfileResolvent laws S (Matrix.scalar ι z) ξ
    conj z * G (Sum.inl i) q - ξ * G (Sum.inr i) q +
      (∑ j, ∫ x, ((Real.sqrt (S j i) * x (j, i) : ℝ) : ℂ) *
        originalProfileResolvent S (Matrix.scalar ι z) ξ x (Sum.inl j) q ∂originalFlatEntryMeasure laws) =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q := by
  intro G
  let R := originalProfileResolvent S (Matrix.scalar ι z) ξ
  let μ := originalFlatEntryMeasure laws
  have h1 := (originalProfileResolvent_entry_integrable laws S (Matrix.scalar ι z) hξ (Sum.inl i) q).const_mul (conj z)
  have h2 := (originalProfileResolvent_entry_integrable laws S (Matrix.scalar ι z) hξ (Sum.inr i) q).const_mul ξ
  have h3 : Integrable (fun x => ∑ j, ((Real.sqrt (S j i) * x (j, i) : ℝ) : ℂ) * R x (Sum.inl j) q) μ :=
    integrable_finsetSum _ (fun j _ => original_noise_resolvent_product_integrable laws S (Matrix.scalar ι z) hξ j i (Sum.inl j) q)
  have h := integral_congr_ae (ae_of_all μ (fun x => originalProfileResolvent_lower_row S z hξ x i q))
  change (∫ x, conj z * R x (Sum.inl i) q - ξ * R x (Sum.inr i) q +
    (∑ j, ((Real.sqrt (S j i) * x (j, i) : ℝ) : ℂ) * R x (Sum.inl j) q) ∂μ) =
      ∫ _ : ι × ι → ℝ, (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (Sum.inr i) q ∂μ at h
  have h12 : Integrable (fun x => conj z * R x (Sum.inl i) q - ξ * R x (Sum.inr i) q) μ := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun j _ => original_noise_resolvent_product_integrable laws S (Matrix.scalar ι z) hξ j i (Sum.inl j) q),
    integral_const, probReal_univ, one_smul] at h
  simpa only [G, R, expectedOriginalProfileResolvent_apply laws S (Matrix.scalar ι z) hξ] using! h

end PeriodicBands
