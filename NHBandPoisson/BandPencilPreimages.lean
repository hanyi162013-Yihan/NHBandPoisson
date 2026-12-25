module

public import NHBandPoisson.BandPencilRootComparison
public import NHBandPoisson.GaussianRowSpectralChart

/-! Outside simultaneous resolvent numerator and denominator zeros, the
sampled determinant roots are genuine preimages of the row resolvent. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Polynomial BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

theorem eval_shiftedDetPolynomial_eq_zero_iff_isRoot (A : BandMatrix W ℓ) (w : ℂ) :
    (shiftedDetPolynomial A).eval w = 0 ↔ A.charpoly.IsRoot w := by
  unfold Polynomial.IsRoot
  rw [eval_shiftedDetPolynomial, eval_charpoly_eq_det_neg_shifted, Matrix.det_neg]
  simp

/-- If the principal cofactor at each eigenvalue is nonzero, a fresh
Gaussian row gives no cancellation of any of the resolvent poles. -/
theorem ae_rowReplacementDetPolynomial_ne_zero_at_spectrum {σ : ℝ≥0} (hσ : 0 < σ)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (k : J) (hk : e k = i)
    (hMinor : ∀ w, A.charpoly.IsRoot w → (principalMinor (shiftedBandMatrix A w) i).det ≠ 0) :
    ∀ᵐ y ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
      ∀ w, (shiftedDetPolynomial A).eval w = 0 →
        (rowReplacementDetPolynomial A i (embeddedGaussianRow e y)).eval w ≠ 0 := by
  let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
  have hEach (w : ℂ) (hw : A.charpoly.IsRoot w) :
      ∀ᵐ y ∂μ, (rowReplacementDetPolynomial A i (embeddedGaussianRow e y)).eval w ≠ 0 := by
    let b := rowDetCoefficient A i e w
    let τ := gaussianRowActionVariance σ b
    have hk' : b k ≠ 0 := by
      change rowDetCoefficient A i e w k ≠ 0
      rw [rowDetCoefficient_eq_pinCandidate_mul_minor A i e w (hMinor w hw), hk,
        pinnedRowCandidate_at_pin, one_mul]
      exact hMinor w hw
    have hτ : 0 < τ := gaussianRowActionVariance_pos hσ ⟨k,hk'⟩
    have hNull : ∀ᵐ v : ℂ ∂circularGaussian τ, v ≠ 0 := by
      rw [circularGaussian_eq_withDensity hτ.ne']
      have hv : ∀ᵐ v : ℂ ∂volume, v ≠ 0 := by rw [ae_iff]; simp
      exact (withDensity_absolutelyContinuous _ _).ae_le hv
    have hS : Measurable (gaussianRowAction b) := (continuous_gaussianRowAction b).measurable
    have hMap : μ.map (gaussianRowAction b) = circularGaussian τ :=
      map_gaussianRowAction_circularGaussian σ b
    have hAction : ∀ᵐ y ∂μ, gaussianRowAction b y ≠ 0 :=
      (ae_map_iff hS.aemeasurable (measurableSet_singleton (0 : ℂ)).compl).mp (hMap ▸ hNull)
    filter_upwards [hAction] with y hy
    rw [eval_rowReplacementDetPolynomial_embeddedGaussianRow]
    exact hy
  have hAll : ∀ᵐ y ∂μ, ∀ j : Fin (Fintype.card (Site W ℓ)),
      (rowReplacementDetPolynomial A i (embeddedGaussianRow e y)).eval (orderedEigenvalues A j) ≠ 0 :=
    ae_all_iff.mpr fun j ↦ hEach _ (orderedEigenvalues_isRoot A j)
  filter_upwards [hAll] with y hy w hw
  have hw' := (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A w).mp hw
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A w).mp
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hw')
  rw [← hj]
  exact hy j

theorem rowResolventPencil_isRoot_iff_regular_preimage (A : BandMatrix W ℓ)
    (i : Site W ℓ) (b : BandVector W ℓ) (z w : ℂ)
    (hz : (shiftedDetPolynomial A).eval z ≠ 0)
    (hc : ∀ v, (shiftedDetPolynomial A).eval v = 0 →
      (rowReplacementDetPolynomial A i b).eval v ≠ 0) :
    (rowResolventPencil A i b z).IsRoot w ↔ (shiftedDetPolynomial A).eval w ≠ 0 ∧
      rowResolventQuotient A i b w = rowResolventQuotient A i b z := by
  have hNZ : (rowResolventPencil A i b z).IsRoot w → (shiftedDetPolynomial A).eval w ≠ 0 := by
    intro hp hw
    unfold Polynomial.IsRoot rowResolventPencil at hp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero, zero_sub] at hp
    exact (mul_ne_zero hz (hc w hw)) (neg_eq_zero.mp hp)
  exact ⟨fun hp ↦ ⟨hNZ hp,
    (rowResolventPencil_isRoot_iff_quotient_eq A i b z w hz (hNZ hp)).mp hp⟩,
    fun ⟨hw, hp⟩ ↦ (rowResolventPencil_isRoot_iff_quotient_eq A i b z w hz hw).mpr hp⟩

theorem bandPencilRegressedCoefficients_zero_at_pin (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (z : ℂ) (j : J)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hb : ∃ k, pinnedRowCandidate A z i (e k) ≠ 0) :
    bandPencilRegressedCoefficients A i e (fun k ↦ pinnedRowCandidate A z i (e k)) z j = 0 := by
  let b (k : J) := pinnedRowCandidate A z i (e k)
  let D := (principalMinor (shiftedBandMatrix A z) i).det
  let V : ℂ := ((∑ k, ‖b k‖ ^ 2 : ℝ) : ℂ)
  have hV : V ≠ 0 := by
    obtain ⟨k,hk⟩ := hb
    apply Complex.ofReal_ne_zero.mpr
    exact (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
      (Finset.single_le_sum (f := fun l ↦ ‖b l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))).ne'
  have hRow (k : J) : rowDetCoefficient A i e z k = b k*D :=
    rowDetCoefficient_eq_pinCandidate_mul_minor A i e z hz k
  have hCoeff : bandPencilPinCoefficient A i e b z = D := by
    unfold bandPencilPinCoefficient
    simp_rw [hRow]
    have he (k : J) : b k*D*conj (b k) = (b k*conj (b k))*D := by ring
    simp_rw [he, ← Finset.sum_mul, sum_mul_conj_eq_norm_sq]
    change V*D/V = D
    rw [mul_comm V, mul_div_cancel_right₀ _ hV]
  change rowDetCoefficient A i e z j - bandPencilPinCoefficient A i e b z * b j = 0
  rw [hRow,hCoeff,mul_comm (b j) D,sub_self]

/-- Every counted simple root of the sampled band pencil is a preimage
other than the marked point. -/
theorem bandPencilRegularRootCount_le_resolvent_companions (A : BandMatrix W ℓ)
    (i : Site W ℓ) (e : J ↪ Site W ℓ) (x y : J → ℂ) (z u : ℂ) (r : ℝ) (j : J)
    (hA : ∀ k, A i k = 0)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det ≠ 0)
    (hb : ∃ k, pinnedRowCandidate A z i (e k) ≠ 0)
    (hNot : (shiftedDetPolynomial (addGaussianRow A i e x)).eval z ≠ 0)
    (hN : gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) x - z ≠ 0 ∨
      gaussianRowAction (fun j ↦ pinnedRowCandidate A z i (e j)) y ≠ 0)
    (hc : ∀ w, (shiftedDetPolynomial (addGaussianRow A i e x)).eval w = 0 →
      (rowReplacementDetPolynomial (addGaussianRow A i e x) i (embeddedGaussianRow e y)).eval w ≠ 0) :
    let b (k : J) := pinnedRowCandidate A z i (e k)
    let X := addGaussianRow A i e x
    let F := rowResolventQuotient X i (embeddedGaussianRow e y)
    bandPencilRegularRootCount A i e b j u r (gaussianPencilRow b z (x,y)) ≤
      (↑({w : ℂ | w ∈ Metric.ball u r ∧ w ≠ z ∧
        (shiftedDetPolynomial X).eval w ≠ 0 ∧ F w = F z} : Set ℂ).encard : ℝ≥0∞) := by
  intro b X F
  let p := gaussianPencilRow b z (x,y)
  unfold bandPencilRegularRootCount guardedAffineRootCount
  apply ENat.toENNReal_mono
  apply encard_le_encard
  intro w hw
  have hv : bandPencilValue A i e p.1 p.2 w = 0 := hw.2.2.1
  have hRoot : (rowResolventPencil X i (embeddedGaussianRow e y) z).IsRoot w := by
    unfold Polynomial.IsRoot
    rw [eval_rowResolventPencil_eq_sampledBandPencil A i e x y z w hA hz hN]
    change _ * bandPencilValue A i e p.1 p.2 w = 0
    rw [hv,mul_zero]
  have hOther : w ≠ z := by
    intro he
    subst w
    exact hw.2.1 (bandPencilRegressedCoefficients_zero_at_pin A i e z j hz hb)
  exact ⟨hw.1,hOther,
    (rowResolventPencil_isRoot_iff_regular_preimage X i (embeddedGaussianRow e y)
      z w hNot hc).mp hRoot⟩

end NHBandPoisson
