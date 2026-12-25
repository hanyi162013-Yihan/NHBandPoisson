module

public import NHBandPoisson.CrossoverArcScaledCutoff

/-! Applying the smooth comparison to a trace multiplied by the scaled
cutoff, with the cutoff derivative restricted to its collar. -/

@[expose] public noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverWirtingerBar_mul {f g : ℂ→ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    crossoverWirtingerBar (fun w ↦ f w*g w) z =
      f z*crossoverWirtingerBar g z+g z*crossoverWirtingerBar f z := by
  change crossoverWirtingerBar (f*g) z=_
  unfold crossoverWirtingerBar
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem exists_norm_crossoverArcRestriction_trace_le :
    ∃ C≥(0:ℝ), ∀ {f : ℂ→ℂ}, ContDiff ℝ 1 f →
      ∀ {J A B E : ℝ}, 2≤J → 0≤A → 0≤B → 0≤E →
      (∀ z∈ball (0:ℂ) (2*J), ‖crossoverWirtingerBar f z‖≤A) →
      (∀ z∈ball (0:ℂ) (2*J), ‖f z‖≤B*(1+‖z‖*E)) →
      Real.pi*‖f 1-f 0‖≤A*(14*Real.pi+4*Real.pi*Real.log J)+
        C*B*(1/J+2*E)*(4*Real.pi*Real.log 2) := by
  obtain ⟨C,hC,hχ⟩ := exists_crossoverArcScaledCutoff
  refine ⟨C,hC,?_⟩
  intro f hf J A B E hJ hA hB hE hDeriv hTrace
  have hJ₀ : 0<J := by linarith
  obtain ⟨χ,hχdiff,hχc,hχNorm,hOne,hZero,hCap⟩ := hχ J hJ₀
  let g : ℂ→ℂ := χ*f
  let Q (z : ℂ) := ENNReal.ofReal ‖crossoverWirtingerBar f z‖
  let S (z : ℂ) := ENNReal.ofReal (‖f z‖*‖crossoverWirtingerBar χ z‖)
  have hg : ContDiff ℝ 1 g := hχdiff.mul hf
  have hgc : HasCompactSupport g := hχc.mul_right
  have hQ : Measurable Q := ENNReal.measurable_ofReal.comp
    (crossoverWirtingerBar_continuous hf).norm.measurable
  have hMul (z : ℂ) : crossoverWirtingerBar g z =
      χ z*crossoverWirtingerBar f z+f z*crossoverWirtingerBar χ z :=
    crossoverWirtingerBar_mul (hχdiff.differentiable one_ne_zero z) (hf.differentiable one_ne_zero z)
  have hMain (z : ℂ) (_ : z∈ball 0 (2*J)) : ENNReal.ofReal ‖crossoverWirtingerBar g z‖≤Q z+S z := by
    have hχ' : ‖χ z*crossoverWirtingerBar f z‖≤‖crossoverWirtingerBar f z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχNorm z)
    rw [hMul,← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (f z)]
    exact add_le_add hχ' le_rfl
  have hOutside (z : ℂ) (hz : z∉ball 0 (2*J)) : crossoverWirtingerBar g z=0 := by
    have hz' : 2*J≤‖z‖ := by
      apply le_of_not_gt
      simpa only [mem_ball,dist_zero_right] using hz
    obtain ⟨hχ₀,hχ'₀⟩ := hZero z hz'
    rw [hMul,hχ₀,hχ'₀,zero_mul,mul_zero,add_zero]
  have hInterior (z : ℂ) (hz : z∈ball 0 (2*J)) : Q z≤ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal (hDeriv z hz)
  have hSupport (z : ℂ) (hz : ‖z‖≤J) : S z=0 := by
    unfold S
    rw [(hOne z hz).2,norm_zero,mul_zero,ENNReal.ofReal_zero]
  have hShell (z : ℂ) (hz : ‖z‖∈Ioo J (2*J)) :
      S z≤ENNReal.ofReal ((C*B)/J*(1+‖z‖*E)) := by
    apply ENNReal.ofReal_le_ofReal
    have hd := hTrace z (by simpa only [mem_ball,dist_zero_right] using hz.2)
    refine (mul_le_mul hd (hCap z) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h := norm_crossoverArcRestriction_smooth_trace_le hg hgc hJ hA (mul_nonneg hC hB) hE hQ
    hMain hOutside hInterior hSupport hShell
  have hg₀ : g 0=f 0 := by
    change χ 0*f 0=f 0
    rw [(hOne 0 (by simpa using hJ₀.le)).1,one_mul]
  have hg₁ : g 1=f 1 := by
    change χ 1*f 1=f 1
    rw [(hOne 1 (by simpa only [norm_one] using (show 1≤J by linarith))).1,one_mul]
  rwa [hg₀,hg₁] at h

end NHBandPoisson
