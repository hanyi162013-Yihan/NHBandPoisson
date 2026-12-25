module

public import NHBandPoisson.SiteMinorJoiningMoments

/-! Sum the resolvent terms through the neighbors of a shortened block. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

def minorBlockNeighbors (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (a : Fin ℓ) :
    Finset (DeletedBlock a) :=
  Finset.univ.filter fun u ↦ R a u.val

theorem lintegral_exteriorToShortened_le_sum (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hR : ∀ ⦃u v⦄, R u v → R v u) (hW : 0<W) (z : ℂ) (a : Site W ℓ) (b : DeletedBlock a.1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j = 0) :
    (∫⁻ A, squareMassPower p (exteriorToShortened (shiftedBandMatrix A z) a b)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ∑ u ∈ minorBlockNeighbors R a.1, ENNReal.ofReal (2*(W : ℝ)) *
        ∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 b u)
          ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  let s := minorBlockNeighbors R a.1
  let F (u : DeletedBlock a.1) (A : BandMatrix W ℓ) :=
    deletedBlockGreen (shiftedBandMatrix A z) a.1 b u * shortenedJoiningCol A a u
  have hF (u : DeletedBlock a.1) : Measurable (F u) :=
    measurable_matrixMul_complex (measurable_deletedBlockGreen z a.1 b u) (measurable_shortenedJoiningCol a u)
  calc
    _ ≤ ∫⁻ A, ∑ u ∈ s, squareMassPower p (F u A) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hSupp] with A ha
      have he : exteriorToShortened (shiftedBandMatrix A z) a b = ∑ u ∈ s, F u A := by
        unfold exteriorToShortened
        simp_rw [shortenedJoiningCol_shifted]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        have hn : ¬R u.val a.1 := by
          intro hu'
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR hu'⟩)
        have h0 : shortenedJoiningCol A a u = 0 := by
          ext i j
          exact ha (u.val,i) (a.1,j.val) hn
        simp only [F,h0,Matrix.mul_zero]
      rw [he]
      exact squareMassPower_finset_sum_le hp hp' s (fun u ↦ F u A)
    _ = ∑ u ∈ s, ∫⁻ A, squareMassPower p (F u A) ∂μ :=
      lintegral_finsetSum s (fun u _ ↦ (measurable_squareMassPower p).comp (hF u))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      exact lintegral_shortenedJoiningCol_mul_le P hW z a b u (fun _ _ ↦ hR hu') hp.le (by linarith)

theorem lintegral_shortenedToExterior_le_sum (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (hW : 0<W) (z : ℂ) (a : Site W ℓ) (b : DeletedBlock a.1)
    {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (hSupp : ∀ᵐ A ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1),
      ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j = 0) :
    (∫⁻ A, squareMassPower p (shortenedToExterior (shiftedBandMatrix A z) a b)
      ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1)) ≤
      ∑ u ∈ minorBlockNeighbors R a.1, ENNReal.ofReal (2*(W : ℝ)) *
        ∫⁻ A, squareMassPower p (deletedBlockGreen (shiftedBandMatrix A z) a.1 u b)
          ∂supportedBoxLaw (fun v : Site W ℓ × Site W ℓ ↦ R v.1.1 v.2.1) := by
  let P : BoxEntrySupport W ℓ := fun v ↦ R v.1.1 v.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let μ := supportedBoxLaw P
  let s := minorBlockNeighbors R a.1
  let F (u : DeletedBlock a.1) (A : BandMatrix W ℓ) :=
    shortenedJoiningRow A a u * deletedBlockGreen (shiftedBandMatrix A z) a.1 u b
  have hF (u : DeletedBlock a.1) : Measurable (F u) :=
    measurable_matrixMul_complex (measurable_shortenedJoiningRow a u) (measurable_deletedBlockGreen z a.1 u b)
  calc
    _ ≤ ∫⁻ A, ∑ u ∈ s, squareMassPower p (F u A) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hSupp] with A ha
      have he : shortenedToExterior (shiftedBandMatrix A z) a b = ∑ u ∈ s, F u A := by
        unfold shortenedToExterior
        simp_rw [shortenedJoiningRow_shifted]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hu
        have hn : ¬R a.1 u.val := fun hu' ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu'⟩)
        have h0 : shortenedJoiningRow A a u = 0 := by
          ext i j
          exact ha (a.1,i.val) (u.val,j) hn
        simp only [F,h0,Matrix.zero_mul]
      rw [he]
      exact squareMassPower_finset_sum_le hp hp' s (fun u ↦ F u A)
    _ = ∑ u ∈ s, ∫⁻ A, squareMassPower p (F u A) ∂μ :=
      lintegral_finsetSum s (fun u _ ↦ (measurable_squareMassPower p).comp (hF u))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      exact lintegral_shortenedJoiningRow_mul_le P hW z a b u
        (fun _ _ ↦ (Finset.mem_filter.mp hu).2) hp.le (by linarith)

end NHBandPoisson
