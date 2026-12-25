module

public import NHBandPoisson.CrossoverArcTraceCutoff

/-! For local holomorphic root branches, the antiholomorphic derivative
of the weighted trace comes only from the planar test function. -/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace NHBandPoisson

theorem crossoverWirtingerBar_weighted_root {u w f : ℂ→ℂ} {z du dw : ℂ}
    (hu : HasDerivAt u du z) (hw : HasDerivAt w dw z) (hf : DifferentiableAt ℝ f (u z)) :
    crossoverWirtingerBar (fun s ↦ w s*f (u s)) z=
      w z*star du*crossoverWirtingerBar f (u z) := by
  have hRealU : DifferentiableAt ℝ u z := hu.hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  have hRealW : DifferentiableAt ℝ w z := hw.hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  change crossoverWirtingerBar (fun s ↦ w s*(f∘u) s) z=_
  rw [crossoverWirtingerBar_mul hRealW (hf.comp z hRealU)]
  change w z*crossoverWirtingerBar (fun s ↦ f (u s)) z+
    f (u z)*crossoverWirtingerBar w z=_
  rw [crossoverWirtingerBar_eq_zero_of_hasDerivAt hw,
    crossoverWirtingerBar_comp_hasDerivAt hu hf,mul_zero,add_zero,mul_assoc]

private theorem crossoverWirtingerBar_sum {I : Type*} [Fintype I]
    (g : I→ℂ→ℂ) (z : ℂ) (hg : ∀ i, DifferentiableAt ℝ (g i) z) :
    crossoverWirtingerBar (fun s ↦ ∑ i,g i s) z=∑ i,crossoverWirtingerBar (g i) z := by
  classical
  have hd := HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ ↦ (hg i).hasFDerivAt)
  unfold crossoverWirtingerBar
  rw [hd.fderiv]
  simp only [sum_apply,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]

theorem crossoverWirtingerBar_weighted_rootTrace {I : Type*} [Fintype I]
    (u w : I→ℂ→ℂ) (f : ℂ→ℂ) (z : ℂ) (du dw : I→ℂ)
    (hu : ∀ i, HasDerivAt (u i) (du i) z) (hw : ∀ i, HasDerivAt (w i) (dw i) z)
    (hf : ∀ i, DifferentiableAt ℝ f (u i z)) :
    crossoverWirtingerBar (fun s ↦ ∑ i,w i s*f (u i s)) z=
      ∑ i,w i z*star (du i)*crossoverWirtingerBar f (u i z) := by
  have hRealU (i : I) : DifferentiableAt ℝ (u i) z :=
    (hu i).hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  have hRealW (i : I) : DifferentiableAt ℝ (w i) z :=
    (hw i).hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  rw [crossoverWirtingerBar_sum (fun i s ↦ w i s*f (u i s)) z
    (fun i ↦ (hRealW i).mul ((hf i).comp z (hRealU i)))]
  exact Finset.sum_congr rfl (fun i _ ↦ crossoverWirtingerBar_weighted_root (hu i) (hw i) (hf i))

end NHBandPoisson
