module

public import NHBandPoisson.CrossoverPositiveTraceEntryReadout
public import NHBandPoisson.CrossoverGaussianComplexQuarticPairing

/-! The entry-by-entry Wick covariance reduces to a matching
diagonal or a complex shear paired with its conjugate. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverPositiveWordPairCovariance {k : ℕ} (v c : ℝ) (l l' : Fin 6) (i j i' j' : Fin k) : ℂ :=
  let p := crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j
  let q := crossoverPositiveTraceEntry (crossoverPositiveWordShape l') i' j'
  p.1*q.1*crossoverFrameComplexPairCovariance (crossoverAdjacentCovarianceMatrix v c)
    (crossoverPositiveWordSite l,p.2) (crossoverPositiveWordSite l',q.2)

theorem crossoverGaussianComplexCoordinatePair_eq_wordCovariance {k : ℕ}
    (v c : ℝ) (l l' : Fin 6) (i j i' j' : Fin k) :
    crossoverGaussianComplexCoordinatePair (crossoverAdjacentFrameCovariance K[k] v c)
      (fun b ↦ (crossoverPositiveWordEntryIndex l i j b).swap)
      (fun b ↦ (crossoverPositiveWordEntryIndex l' i' j' b).swap)
      (crossoverPositiveWordEntryWeight l i j) (crossoverPositiveWordEntryWeight l' i' j')=
      crossoverPositiveWordPairCovariance v c l l' i j i' j' := by
  let p := crossoverPositiveTraceEntry (crossoverPositiveWordShape l) i j
  let q := crossoverPositiveTraceEntry (crossoverPositiveWordShape l') i' j'
  let V := crossoverAdjacentCovarianceMatrix v c
  let C : ℂ := V (crossoverPositiveWordSite l) (crossoverPositiveWordSite l')
  let a := crossoverOrientedComponentRealWeight p.2
  let b := crossoverOrientedComponentRealWeight q.2
  let u := crossoverOrientedComponentRealLabel p.2
  let w := crossoverOrientedComponentRealLabel q.2
  change (∑ r : Fin 2,∑ s : Fin 2,(p.1*a r)*(q.1*b s)*
    ((if u r=w s then V (crossoverPositiveWordSite l) (crossoverPositiveWordSite l') else 0:ℝ):ℂ))=_
  have hTerm (r s : Fin 2) : (p.1*a r)*(q.1*b s)*
      ((if u r=w s then V (crossoverPositiveWordSite l) (crossoverPositiveWordSite l') else 0:ℝ):ℂ)=
      (p.1*q.1*C)*(a r*b s*(if u r=w s then 1 else 0)) := by
    by_cases h : u r=w s
    · simp only [h,ite_true,mul_one,C]
      ring
    · simp [h]
  simp_rw [hTerm,← Finset.mul_sum]
  have h := crossoverOriented_real_covariance_match p.2 q.2
  change (∑ r : Fin 2,∑ s : Fin 2,a r*b s*(if u r=w s then 1 else 0))=
    crossoverFrameComplexPairMatch p.2 q.2 at h
  rw [h]
  unfold crossoverPositiveWordPairCovariance crossoverFrameComplexPairCovariance
  change p.1*q.1*C*crossoverFrameComplexPairMatch p.2 q.2=_
  rw [mul_assoc]

end NHBandPoisson
