module

public import NHBandPoisson.GinibreNearestEigenlineFailure
public import NHBandPoisson.GinibreEigenlineMicroscopicHermitianTail

/-! Uniform microscopic-disk estimates imply the same tightness
for any fixed number of nearest eigenvalues. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem exists_ginibreLargeDisk_lowerTail_le (m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ R : ℝ,0<R ∧ (m:ℝ)<R^2 ∧ R^2/(R^2-(m:ℝ))^2≤ε/4 := by
  let u := max (2*(m:ℝ)+1) (16/ε)
  let R := Real.sqrt u
  have hU : 2*(m:ℝ)+1≤u := le_max_left _ _
  have hU' : 16/ε≤u := le_max_right _ _
  have hM : (0:ℝ)≤(m:ℝ) := Nat.cast_nonneg _
  have hu : 0<u := by linarith only [hM,hU]
  have hR : 0<R := Real.sqrt_pos.mpr hu
  have he : R^2=u := Real.sq_sqrt hu.le
  have hm : (m:ℝ)<u := by linarith only [hM,hU]
  refine ⟨R,hR,he.symm ▸ hm,?_⟩
  rw [he]
  have h : u/2≤u-(m:ℝ) := by linarith only [hU]
  have hDen : (u/2)^2≤(u-(m:ℝ))^2 := pow_le_pow_left₀ (by positivity) h 2
  calc
    _ ≤ u/(u/2)^2 := div_le_div_of_nonneg_left hu.le (by positivity) hDen
    _ = 4/u := by field_simp; ring
    _ ≤ ε/4 := by
      apply (div_le_iff₀ hu).mpr
      have H := (div_le_iff₀ hε).mp hU'
      nlinarith only [H]

theorem ginibreNearestEigenlines_tight_of_disk_tight {W L : ℕ→ℕ} {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1)
    (hWide : Tendsto (fun n ↦ (W n:ℝ)/ginibreUnfoldingScale (W n) (L n)) atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤L n) (m : ℕ)
    (S : ∀ n,ℂ→ℝ→Set (BandMatrix (W n) (L n)))
    (hDisk : ∀ R>0,∀ ε>0,∃ t>0,∀ᶠ n in atTop,∀ a∈bulk δ,
      (matrixLaw (W n) (L n)).real
        (eigenlineWindowFailures (closedBall a (R/ginibreUnfoldingScale (W n) (L n))) (S n a t))≤ε) :
    ∀ ε>0,∃ t>0,∀ᶠ n in atTop,∀ a∈bulk δ,
      (matrixLaw (W n) (L n)).real (ginibreNearestEigenlineFailures m a (S n a t))≤ε := by
  intro ε hε
  obtain ⟨R,hR,hm,hTail⟩ := exists_ginibreLargeDisk_lowerTail_le m hε
  obtain ⟨t,ht,hT⟩ := hDisk R hR (ε/2) (half_pos hε)
  have hCount := eventually_uniform_ginibreBandDiskCountBelow_le hδ hδ' hWide hL R hR.le m hm
    (show 0<ε/4 by positivity)
  have hSizes := eventually_large_ringGinibreWidth hWide (hL.mono fun _ h ↦ by omega) (k:=1) (by omega)
  refine ⟨t,ht,?_⟩
  filter_upwards [hT,hCount,hSizes] with n hn hN hSz a ha
  have hS : 0<ginibreUnfoldingScale (W n) (L n) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hSz.1 hSz.2.1))
  refine (measureReal_ginibreNearestEigenlineFailures_le hS R a m (S n a t)).trans ?_
  linarith only [hn a ha,hN a ha,hTail]

end NHBandPoisson
