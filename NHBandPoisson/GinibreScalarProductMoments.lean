module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! Hölder's inequality transfers moment bounds and errors through the
three factors of the normalized scalar determinant. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem eLpNorm_complex_mul_le {μ : Measure Ω} {f g : Ω → ℂ} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f*g) r μ≤eLpNorm f p μ*eLpNorm g q μ := by
  simpa only [Pi.smul_def,smul_eq_mul,Pi.mul_def] using
    (eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) hf hg)

theorem eLpNorm_mul_three_ginibre_le (μ : Measure Ω) (f g h : Ω → ℂ) {p q s : ℝ≥0∞}
    [ENNReal.HolderTriple q q p] [ENNReal.HolderTriple s s q]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    eLpNorm (f*g*h) p μ≤eLpNorm f q μ*(eLpNorm g s μ*eLpNorm h s μ) := by
  rw [mul_assoc]
  exact (eLpNorm_complex_mul_le (p:=q) (q:=q) (r:=p) hf (hg.mul hh)).trans
    (mul_le_mul' le_rfl (eLpNorm_complex_mul_le (p:=s) (q:=s) (r:=q) hg hh))

theorem eLpNorm_mul_three_sub_one_ginibre_le (μ : Measure Ω) (f g h : Ω → ℂ)
    {p q s : ℝ≥0∞} [ENNReal.HolderTriple q q p] [ENNReal.HolderTriple s s q] (hp : 1≤p)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    eLpNorm (f*g*h-1) p μ≤
      eLpNorm (f-1) q μ*(eLpNorm g s μ*eLpNorm h s μ)+
        eLpNorm (g-1) q μ*eLpNorm h q μ+eLpNorm (h-1) p μ := by
  rw [show f*g*h-1=(f-1)*g*h+(g-1)*h+(h-1) by ring]
  calc
    _ ≤ eLpNorm ((f-1)*g*h+(g-1)*h) p μ+eLpNorm (h-1) p μ := eLpNorm_add_le hp
    _ ≤ (eLpNorm ((f-1)*g*h) p μ+eLpNorm ((g-1)*h) p μ)+eLpNorm (h-1) p μ :=
      add_le_add (eLpNorm_add_le hp) le_rfl
    _ ≤ _ := by
      exact add_le_add (add_le_add (eLpNorm_mul_three_ginibre_le μ _ g h
        (hf.sub aestronglyMeasurable_const) hg hh)
        (eLpNorm_complex_mul_le (p:=q) (q:=q) (r:=p) (hg.sub aestronglyMeasurable_const) hh)) le_rfl

end NHBandPoisson
