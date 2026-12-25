module

public import NHBandPoisson.FiniteRadialReadoutDilation
public import NHBandPoisson.PeriodicRadialRankAnchor

/-! A nonzero rescaling of the centered eigenvalues leaves the selected
left and right radial eigenline indices unchanged. -/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

theorem periodicRadialRankLineIndex_mul_scale {W L : ℕ} {r : ℝ} (hr : r ≠ 0)
    (left : Bool) (s : ℝ) (z : ℂ) (q : Fin (Fintype.card (Site W L))) (x : BandMatrix W L) :
    periodicRadialRankLineIndex left (r * s) z q x = periodicRadialRankLineIndex left s z q x := by
  let V := Fin (Fintype.card (Site W L))
  let f (j : V) := (periodicLocationPoints false left s z x j).1
  let g (j : V) := (periodicLocationPoints false left (r * s) z x j).1
  have hg : g = fun j ↦ (r : ℂ) * f j := by
    funext j
    cases left
    · change ((r * s : ℝ) : ℂ) * (orderedEigenvalues x j - z) =
        (r : ℂ) * ((s : ℂ) * (orderedEigenvalues x j - z))
      rw [Complex.ofReal_mul, mul_assoc]
    · change ((r * s : ℝ) : ℂ) * (conj (orderedEigenvalues xᴴ j) - z) =
        (r : ℂ) * ((s : ℂ) * (conj (orderedEigenvalues xᴴ j) - z))
      rw [Complex.ofReal_mul, mul_assoc]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  change finiteRankedReadout (fun j ↦ ‖g j‖) id q q.val = finiteRankedReadout (fun j ↦ ‖f j‖) id q q.val
  rw [hg]
  simp only [finiteRankedReadout, finiteRankedLabel_norm_mul_nonzero f hr']

end NHBandPoisson
