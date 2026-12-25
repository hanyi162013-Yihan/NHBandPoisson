module

public import NHBandPoisson.PoissonMarkSpectral
public import NHBandPoisson.SpectralRowReindex

/-! Appendix C.2. The spectral column on a set of blocks is the trace of
the corresponding compression of a rank-one residue projector. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def pathColumnTrace (I : Finset (Fin n)) (p : OpenSpectralSample W n) : ℂ :=
  ∑ k ∈ I, ∑ i : Fin W, spectralResidueProjector p.1 (orderedEigenvalues p.1 p.2) (k,i) (k,i)

theorem measurable_pathColumnTrace (I : Finset (Fin n)) :
    Measurable (pathColumnTrace (W := W) I) := by
  have hz : Measurable (fun p : OpenSpectralSample W n ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a:=j))
  apply Finset.measurable_fun_sum
  intro k _
  apply Finset.measurable_fun_sum
  intro i _
  simp_rw [spectralResidueProjector_diag]
  exact ((continuous_principalMinor_spectral_joint (k,i)).measurable.div
    continuous_eval_charpoly_derivative_joint.measurable).comp (measurable_fst.prodMk hz)

theorem pathColumnTrace_compl (I : Finset (Fin n)) (p : OpenSpectralSample W n)
    (hs : p.1.charpoly.Separable) : pathColumnTrace I p + pathColumnTrace Iᶜ p = 1 := by
  unfold pathColumnTrace
  rw [Finset.sum_add_sum_compl, ← Fintype.sum_prod_type
    (fun i : Site W n ↦ spectralResidueProjector p.1 (orderedEigenvalues p.1 p.2) i i)]
  exact spectralResidueProjector_trace _ hs (orderedEigenvalues_isRoot _ _)

/-- Rank one removes a factor W from the generic trace bound. -/
theorem pathColumnTrace_block_le (p : OpenSpectralSample W n) (k : Fin n)
    (hmin : ∀ i, (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0) :
    let P := spectralResidueProjector p.1 (orderedEigenvalues p.1 p.2)
    ‖∑ i : Fin W, P (k,i) (k,i)‖ ^ 2 ≤ ∑ i : Fin W, ∑ j : Fin W, ‖P (k,j) (k,i)‖ ^ 2 := by
  intro P
  have hmul (i j : Site W n) : P i i * P j j = P j i * P i j := by
    have he := spectralResidueProjector_entry_eq_pinnedColumn p.1 (orderedEigenvalues_isRoot _ p.2) i
    have h₁ : P j j = P i j * pinnedRowCandidate p.1 (orderedEigenvalues p.1 p.2) i j :=
      he j j (hmin i)
    have h₂ : P j i = P i i * pinnedRowCandidate p.1 (orderedEigenvalues p.1 p.2) i j :=
      he j i (hmin i)
    rw [h₁,h₂]
    ring
  calc
    _ ≤ (∑ i : Fin W, ‖P (k,i) (k,i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = ∑ i : Fin W, ∑ j : Fin W, ‖P (k,j) (k,i)‖ * ‖P (k,i) (k,j)‖ := by
      rw [sq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← norm_mul,hmul,norm_mul]
    _ ≤ ∑ i : Fin W, ∑ j : Fin W, (‖P (k,j) (k,i)‖ ^ 2 + ‖P (k,i) (k,j)‖ ^ 2) / 2 := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg (‖P (k,j) (k,i)‖ - ‖P (k,i) (k,j)‖)]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun (i j : Fin W) ↦ ‖P (k,i) (k,j)‖ ^ 2)]
      ring

theorem pathColumnTrace_row_le (hW : 0 < W) (p : OpenSpectralSample W n) (k : Fin n) (i : Fin W)
    (hmin : (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) (k,i)).det ≠ 0) :
    let P := spectralResidueProjector p.1 (orderedEigenvalues p.1 p.2)
    (∑ j : Fin W, ‖P (k,j) (k,i)‖ ^ 2) ≤ 3 * (W : ℝ) * poissonSampleMark p (k,i) := by
  intro P
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  unfold poissonSampleMark poissonOpenMark
  rw [gaussianRowSpectralMark_eq_columnProjectorMass OpenAdjacent hW _ _
    _ (orderedEigenvalues_isRoot _ _) hmin,ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel₀ _ (by positivity)]
  let e (j : Fin W) : AdjacentRowColumns OpenAdjacent (k,i) := ⟨(k,j),Or.inl rfl⟩
  have hi : Function.Injective e := fun a b h ↦ congrArg (fun x ↦ x.val.2) h
  apply Finset.sum_le_sum_of_injOn e hi.injOn
    (Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_univ _)
  · exact fun _ _ ↦ le_rfl
  · exact fun _ _ _ ↦ sq_nonneg _

theorem pathColumnTrace_sq_le (hW : 0 < W) (I : Finset (Fin n)) (p : OpenSpectralSample W n)
    (hmin : ∀ i, (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0) :
    ‖pathColumnTrace I p‖ ^ 2 ≤ (3 * (W : ℝ) * I.card) *
      ∑ i ∈ I ×ˢ Finset.univ, poissonSampleMark p i := by
  let P := spectralResidueProjector p.1 (orderedEigenvalues p.1 p.2)
  let f (k : Fin n) := ∑ i : Fin W, P (k,i) (k,i)
  calc
    _ ≤ (∑ k ∈ I, ‖f k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (I.card : ℝ) * ∑ k ∈ I, ‖f k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (I.card : ℝ) * ∑ k ∈ I, ∑ i : Fin W, 3 * (W : ℝ) * poissonSampleMark p (k,i) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun k _ ↦ (pathColumnTrace_block_le p k hmin).trans
        (Finset.sum_le_sum fun i _ ↦ pathColumnTrace_row_le hW p k i (hmin _))
    _ = _ := by
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum]
      ring

end NHBandPoisson
